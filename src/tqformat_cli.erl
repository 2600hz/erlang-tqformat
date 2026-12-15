-module(tqformat_cli).

%% API
-export([main/1, default_opts/0, do/1, opts/0]).

-type style() :: truqu | kazoo.

-type opts() :: #{ width := pos_integer()
                 , mode := overwrite | verify | {write, file:name_all()}
                 , verbose := boolean()
                 , files := [stdin | file:name_all()]
                 , parallel := boolean()
                 , style := style()
                 }.

-export_type([opts/0, style/0]).

%%==============================================================================================
%% API
%%==============================================================================================

-spec main(any()) -> any().
main([]) -> help();
main(Argv) ->
  io:setopts([binary, {encoding, unicode}]),
  case getopt:parse(opts(), Argv) of
    {ok, {ArgOpts, []}} -> do(ArgOpts);
    {ok, {ArgOpts, ExtraFiles}} -> do([{files, ExtraFiles} | ArgOpts]);
    {error, Error} ->
      io:put_chars(standard_error, [getopt:format_error(opts(), Error), $\n, $\n]),
      help()
  end.

-spec do(proplists:proplist()) -> any().
do(Args) -> exec(parse_opts(Args)).

-spec opts() -> [tuple()].
opts() ->
  [ {width, $w, "width", {integer, 96}, "width of paper"}
  , {style, undefined, "style", string, "formatting style (truqu | kazoo)"}
  , {verify, undefined, "verify", undefined, "verify only (no write)"}
  , {verbose, undefined, "verbose", undefined, "verbose"}
  , {sequential, $s, "sequential", undefined, "format files sequentially"}
  , {files, undefined, undefined, string, "files to format/verify"}
  , {version, $v, "version", undefined, "show version"}
  ].

%%==============================================================================================
%% Internal functions -- Help
%%==============================================================================================

-spec help() -> ok.
help() ->
  GithubURL = "https://github.com/truqu/tqformat",
  io:format( standard_error
           , "tqformat@~s - Find more info and help on GitHub: ~s~n~n"
           , [version(), GithubURL]
           ),
  getopt:usage(opts(), "tqformat").

-spec version() -> string().
version() ->
  _ = application:load(tqformat),
  {ok, Version} = application:get_key(tqformat, vsn),
  Version.

%%==============================================================================================
%% Internal functions -- Args
%%==============================================================================================

parse_opts(Opts) -> parse_opts(Opts, [], default_opts()).

parse_opts([{files, Files} | Rest], Acc, Opts) ->
  parse_opts(Rest, expand_files(Files, Acc), Opts);
parse_opts([{width, W} | Rest], Acc, Opts) -> parse_opts(Rest, Acc, Opts#{width => W});
parse_opts([{style, S} | Rest], Acc, Opts) when S =:= "truqu"; S =:= truqu ->
  parse_opts(Rest, Acc, Opts#{style => truqu});
parse_opts([{style, S} | Rest], Acc, Opts) when S =:= "kazoo"; S =:= kazoo ->
  parse_opts(Rest, Acc, Opts#{style => kazoo});
parse_opts([{style, Other} | _], _, _) -> error_out("Unknown style: " ++ Other, 4);
parse_opts([verify | Rest], Acc, Opts) -> parse_opts(Rest, Acc, Opts#{mode => verify});
parse_opts([verbose | Rest], Acc, Opts) -> parse_opts(Rest, Acc, Opts#{verbose => true});
parse_opts([sequential | Rest], Acc, Opts) -> parse_opts(Rest, Acc, Opts#{parallel => false});
parse_opts([version | _], _, _) ->
  io:put_chars(["tqformat@", version(), $\n]),
  halt(0);
parse_opts([], [], _) -> error_out("Invalid options", 4);
parse_opts([], Acc, Opts) -> Opts#{files => Acc}.

-spec default_opts() -> opts().
default_opts() ->
  #{width => 96, mode => overwrite, verbose => false, files => [], parallel => true, style => truqu}.

-spec expand_files([string(), ...], Files) -> Files | no_return() when
    Files :: [stdin | file:name_all()].
expand_files(_, [stdin]) -> no_combine_stdin_with_files();
expand_files("-", _) -> [stdin];
expand_files(File, Acc) when is_integer(hd(File)) ->
  case filelib:is_regular(File) of
    true -> [File | Acc];
    false ->
      case filelib:wildcard(File) of
        [] ->
          io:format(standard_error, "no file matching '~s'~n", [File]),
          Acc;
        Files -> Files ++ Acc
      end
  end;
expand_files(Files, Acc) -> lists:foldl(fun expand_files/2, Acc, Files).

-spec no_combine_stdin_with_files() -> no_return().
no_combine_stdin_with_files() -> error_out("stdin cannot be combined with other files", 4).

-spec error_out(unicode:chardata(), pos_integer()) -> no_return().
error_out(Msg, Code) ->
  io:put_chars(standard_error, [Msg, $\n, $\n]),
  help(),
  erlang:halt(Code).

%%==============================================================================================
%% Internal functions -- Execution
%%==============================================================================================

-spec exec(opts()) -> any().
%% Files are formatted in batches of at most ?MAX_PARALLEL workers: starting one worker per
%% file exhausts the file descriptors (emfile) on large trees.
-define(MAX_PARALLEL, 32).

exec(#{files := Files, parallel := true} = Opts) ->
  Me = self(),
  lists:foreach(
    fun (Batch) ->
        await([ spawn_monitor(fun () ->
                                    Me ! {self(), format_file(File, Opts)},
                                    ok
                              end) || File <- Batch
              ])
    end,
    batches(Files, ?MAX_PARALLEL)
  );
exec(#{files := Files, parallel := false} = Opts) -> lists:foreach(format_file(_, Opts), Files).

batches([], _) -> [];
batches(Files, N) ->
  {Batch, Rest} = lists:split(min(N, length(Files)), Files),
  [Batch | batches(Rest, N)].

%% A worker that crashes never reports, so wait for its exit too: the run fails instead
%% of hanging.
await([]) -> ok;
await([{Pid, Ref} | Rest]) ->
  receive
    {Pid, _} ->
      erlang:demonitor(Ref, [flush]),
      await(Rest);
    {'DOWN', Ref, process, Pid, Reason} ->
      print_warning({worker_crashed, Reason}),
      erlang:halt(4)
  end.

print_warning(E) -> io:format(standard_error, "~p~n", [E]).

print_warnings(_, []) -> ok;
print_warnings(File, Warnings) ->
  Lines = [format_warning(W) || W <- Warnings],
  io:put_chars(standard_error, ["[warning] ", file_label(File), $\n | Lines]).

file_label(stdin) -> "stdin";
file_label(File) -> File.

format_warning({_File, LineNo, tqformat, {line_too_long, Len, Width}}) ->
  io_lib:format(
    "  - line ~B exceeds line width (~B characters long; max width ~B characters)~n",
    [LineNo, Len, Width]
  );
format_warning(Other) -> io_lib:format("  - ~p~n", [Other]).

-spec format_file(stdin | file:name_all(), opts()) -> ok | no_return().
format_file(File, Opts) ->
  Start = erlang:timestamp(),
  Res = tqformat:format_file(File, Opts),
  format_status(File, Start, erlang:timestamp(), Opts),
  case Res of
    {ok, Warnings} ->
      print_warnings(File, Warnings),
      ok;
    {error, E} ->
      print_warning(E),
      erlang:halt(4)
  end.

format_status(_, _, _, #{verbose := false}) -> ok;
format_status(File, Start, End, #{verbose := true}) ->
  Duration = float_to_list(timer:now_diff(End, Start) / 1000000, [{decimals, 5}]),
  erlang:display({done, File, Duration}).

%% Local variables:
%% mode: erlang
%% erlang-indent-level: 2
%% indent-tabs-mode: nil
%% fill-column: 96
%% coding: utf-8
%% End:
