-module(tqpp).

%% Primitives
-export([t/1, empty/0, comment/1]).

%% Combinators
-export([ indent/2
        , concat_with/2
        , cat/1
        , cat/2
        , vcat/1
        , vcat/2
        , sep/1
        , hsep/1
        , alt/2
        , flat_alt/2
        , grouping/2
        , trail/2
        ]).

%% Rendering
-export([print/2]).

%% Types
-export_types([document/0]).

-type document() ::
        {s, non_neg_integer(), unicode:chardata()}
      | {cat, document(), document()}
      | {flush, document()}
      | {indent, integer(), document()}
      | {flat_alt, document(), document()}
      | {alt, document(), document()}
      | {grouping, document(), [{integer(), document()} | {fa, document(), document()}]}
      | {c, unicode:chardata()}
      | {trail, document(), [document(), ...]}.

%%==============================================================================================
%% Primitives
%%==============================================================================================

-spec t(string()) -> document().
t(T) -> {s, string:length(T), T}.

%% A comment: it takes no width, so it never makes the code before it wrap, and it
%% closes its line, so no layout may put anything after it (see ?EOL_WIDTH).
-spec comment(string()) -> document().
comment(T) -> {c, T}.

%% `trail(Doc, Comments)': Doc followed by end-of-line comments. Whatever is concatenated
%% after it on the same line goes between Doc and the comments, so a separator never ends
%% up behind a comment; the comments are placed when the line ends (flush) or at rendering.
-spec trail(document(), [document(), ...]) -> document().
trail({trail, D, Cs0}, Cs) -> {trail, D, Cs0 ++ Cs};
trail(D, Cs) -> {trail, D, Cs}.

-spec empty() -> document().
empty() -> t([]).

%%==============================================================================================
%% Combinators
%%==============================================================================================

-spec cat(Left :: document(), Right :: document()) -> document().
cat({trail, L, Cs1}, {trail, R, Cs2}) -> {trail, cat(L, R), Cs1 ++ Cs2};
cat({trail, L, Cs}, R) -> {trail, cat(L, R), Cs};
cat(L, {trail, R, Cs}) -> {trail, cat(L, R), Cs};
cat({s, LS, LC}, {s, RS, RC}) -> {s, LS + RS, [LC, RC]};
cat(L, R) -> {cat, L, R}.

-spec vcat(Left :: document(), Right :: document()) -> document().
vcat(Left, Right) -> cat(flush(Left), Right).

-spec concat_with(fun ((D, D) -> D), [D, ...]) -> D when D :: document().
concat_with(F, Xs) -> foldr1(F, Xs).

-spec cat([document(), ...]) -> document().
cat(Xs) -> concat_with(fun cat/2, Xs).

-spec vcat([document(), ...]) -> document().
vcat(Xs) -> concat_with(fun vcat/2, Xs).

-spec hsep([document(), ...]) -> document().
hsep(Docs) -> concat_with(fun (L, R) -> cat([L, t(" "), R]) end, Docs).

-spec sep([document(), ...]) -> document().
sep(Docs) -> grouping(t(" "), [{0, Doc} || Doc <- Docs]).

-spec alt(document(), document()) -> document().
alt({trail, Left, Cs}, {trail, Right, Cs}) -> {trail, alt(Left, Right), Cs};
alt(Left, Right) -> {alt, Left, Right}.

-spec indent(integer(), document()) -> document().
indent(0, Doc) -> Doc;
indent(I, {trail, D, Cs}) -> {trail, indent(I, D), Cs};
indent(I, {indent, I2, D}) -> indent(I + I2, D);
indent(I, Doc) -> {indent, I, Doc}.

-spec flat_alt(document(), document()) -> document().
flat_alt({trail, Left, Cs}, {trail, Right, Cs}) -> trail(flat_alt(Left, Right), Cs);
flat_alt(Left, Right) ->
  case flattened(Left) of
    no_flat -> Right;
    Flat -> {flat_alt, Flat, Right}
  end.

-spec grouping(Sep :: document(), Docs :: [GDoc, ...]) -> document() when
    GDoc :: {Ident :: integer(), document()}
          | {fa, Horizontal :: document(), Vertical :: document()}.
grouping(_, [{_, Doc}]) -> Doc;
grouping(Sep, Docs) ->
  case lift_trail(lists:last(Docs)) of
    {Cs, Last} -> trail(grouping(Sep, lists:droplast(Docs) ++ [Last]), Cs);
    none -> inner_trails(Sep, Docs)
  end.

%% A trail on the last member ends the grouping's last line in either layout.
lift_trail({I, {trail, D, Cs}}) -> {Cs, {I, D}};
lift_trail({fa, {trail, H, Cs}, {trail, V, Cs}}) -> {Cs, {fa, H, V}};
lift_trail(_) -> none.

%% A trail on an earlier member, as X in "case X of": laid out vertically it stays on that
%% member's line; on one line it goes to the end of the line.
inner_trails(Sep, Docs) ->
  Lifted = lists:map(fun lift_trail/1, Docs),
  case lists:append([Cs || {Cs, _} <- Lifted]) of
    [] -> {grouping, Sep, Docs};
    Cs ->
      Bare = [ case L of
                 {_, Member} -> Member;
                 none -> Doc
               end
               || {L, Doc} <- lists:zip(Lifted, Docs)
             ],
      case flattened({grouping, Sep, Bare}) of
        no_flat -> {grouping, Sep, Docs};
        Flat -> {alt, trail(Flat, Cs), {grouping, Sep, Docs}}
      end
  end.

%%==============================================================================================
%% Internal combinators
%%==============================================================================================

-spec flush(document()) -> document().
flush({flush, _} = D) -> D;
flush({trail, D, Cs}) -> flush(resolve_trail(D, Cs));
flush(D) -> {flush, D}.

%% The first comment goes on the document's last line, the others below it.
resolve_trail(D, Cs) -> hsep([D, vcat(Cs)]).

-spec flattened(document()) -> no_flat | document().
flattened({s, _, _} = D) -> D;
flattened({c, _} = D) -> D;
flattened({trail, D, Cs}) -> flattened(resolve_trail(D, Cs));
flattened({cat, L, R}) ->
  case flattened(L) of
    no_flat -> no_flat;
    FlatL ->
      case flattened(R) of
        no_flat -> no_flat;
        FlatR -> cat(FlatL, FlatR)
      end
  end;
flattened({flush, _}) -> no_flat;
flattened({indent, I, D}) ->
  case flattened(D) of
    no_flat -> no_flat;
    FlatD -> {indent, I, FlatD}
  end;
flattened({flat_alt, L, R}) ->
  case flattened(R) of
    no_flat -> L;
    FlatR -> {flat_alt, L, FlatR}
  end;
flattened({alt, L, R}) ->
  case {flattened(L), flattened(R)} of
    {no_flat, no_flat} -> no_flat;
    {no_flat, FlatR} -> FlatR;
    {FlatL, no_flat} -> FlatL;
    {FlatL, FlatR} -> {alt, FlatL, FlatR}
  end;
flattened({grouping, Sep, Docs}) ->
  flattened(concat_with( fun (X, Y) -> cat([X, Sep, Y]) end
                       , lists:map( fun ({_, X}) -> X;
                                        ({fa, X, _}) -> X
                                    end
                                  , Docs
                                  )
                       )).

%%==============================================================================================
%% Internal rendering types
%%==============================================================================================

-record( m
       , { height :: non_neg_integer()
         , last_width :: non_neg_integer()
         , max_width :: non_neg_integer()
         }
       ).
-record(line, {content = [] :: unicode:chardata(), indent = 0 :: integer()}).

%% last_width of a comment. Anything concatenated after it on the same line gets a
%% max_width beyond any paper, so such layouts are only chosen if nothing else exists.
-define(EOL_WIDTH, 16#1000000).

-type lines() :: [#line{}].
-type layout() :: {#m{}, [lines()]}.

%%==============================================================================================
%% Rendering
%%==============================================================================================

-spec print(Paper :: pos_integer(), document()) -> iodata().
print(Paper, Document) ->
  [{_, Lines} | _] = best_layouts(discard_invalid(Paper, interpret(Paper, Document))),
  lists:map(fun print_line/1, Lines).

print_line(L) -> [spacing(L#line.indent), L#line.content, $\n].

-spec spacing(non_neg_integer()) -> iodata().
spacing(0) -> [];
spacing(2) -> "  ";
spacing(4) -> "    ";
spacing(8) -> "        ";
spacing(N) -> spacing_help(N, []).

-spec spacing_help(non_neg_integer(), iodata()) -> iodata().
spacing_help(0, Acc) -> Acc;
spacing_help(N, Acc) when N >= 8 -> spacing_help(N - 8, ["        " | Acc]);
spacing_help(N, Acc) when N >= 4 -> spacing_help(N - 4, ["    " | Acc]);
spacing_help(N, Acc) -> spacing_help(N - 1, [$\s | Acc]).

%%==============================================================================================
%% Interpretation
%%==============================================================================================

-spec interpret(pos_integer(), document()) -> [layout(), ...].
interpret(_, {s, Length, Content}) ->
  [{#m{height = 0, last_width = Length, max_width = Length}, [#line{content = Content}]}];
interpret(_, {c, Content}) ->
  [{#m{height = 0, last_width = ?EOL_WIDTH, max_width = 0}, [#line{content = Content}]}];
interpret(W, {trail, D, Cs}) -> interpret(W, resolve_trail(D, Cs));
interpret(W, {cat, LDoc, RDoc}) ->
  [Ls, Rs] = lists:map(interpret(W, _), [LDoc, RDoc]),
  best_layouts(merge_all([concat_l_rs(W, L, Rs) || L <- Ls]));
interpret(W, {flush, Doc}) -> [flush_l(L) || L <- interpret(W, Doc)];
interpret(W, {indent, I, Doc}) ->
  Layouts = best_layouts(discard_invalid(W - I, interpret(W - I, Doc))),
  [indent_l(L, I) || L <- Layouts];
interpret(W, {flat_alt, LDoc, RDoc}) ->
  [Ls, Rs] = lists:map(interpret(W, _), [LDoc, RDoc]),
  best_layouts(discard_invalid(W, merge(Ls, Rs)));
interpret(W, {alt, LDoc, RDoc}) ->
  [Ls, Rs] = lists:map(interpret(W, _), [LDoc, RDoc]),
  best_layouts(discard_invalid(W, merge(Ls, Rs)));
interpret(W, {grouping, SepDoc, IDocs}) ->
  [Sep] = interpret(W, SepDoc),
  ILayouts = lists:map( fun ({I, Doc}) -> {I, interpret(W, Doc)};
                            ({fa, FDoc, VDoc}) -> {fa, interpret(W, FDoc), interpret(W, VDoc)}
                        end
                      , IDocs
                      ),
  HCatElements = lists:map( fun ({_, Layouts}) -> only_single_line(Layouts);
                                ({fa, Layouts, _}) -> only_single_line(Layouts)
                            end
                          , ILayouts
                          ),
  VCatElements = lists:map( fun ({0, Layouts}) -> Layouts;
                                ({I, Layouts}) -> lists:map(indent_l(_, I), Layouts);
                                ({fa, _, Layouts}) -> Layouts
                            end
                          , ILayouts
                          ),
  Horizontal = foldr1(fun (Xs, Ys) -> concat_ls(W, Xs, Ys, Sep) end, HCatElements),
  Vertical = foldr1(fun (Xs, Ys) -> vconcat_ls(W, Xs, Ys) end, VCatElements),
  best_layouts(discard_invalid(W, merge(Horizontal, Vertical))).

concat_l_rs(_W, L, Rs) -> [concat_l(L, R) || R <- Rs].

concat_ls(W, Ls, Rs, Sep) ->
  Candidates = [concat_l_rs(W, LSep, Rs) || L <- Ls, LSep <- [concat_l(L, Sep)]],
  best_layouts(discard_invalid(W, merge_all(Candidates))).

vconcat_ls(W, Ls, Rs) ->
  Candidates = [concat_l_rs(W, FL, Rs) || L <- Ls, FL <- [flush_l(L)]],
  best_layouts(discard_invalid(W, merge_all(Candidates))).

-spec only_single_line([layout()]) -> [layout()].
only_single_line(Layouts) -> lists:takewhile(fun ({#m{height = H}, _}) -> H == 0 end, Layouts).

%%
%% Concat helpers
%%

-spec concat_l(layout(), layout()) -> layout().
concat_l({#m{height = 0, max_width = 0, last_width = 0}, _}, R) -> R;
concat_l(L, {#m{height = 0, max_width = 0, last_width = 0}, _}) -> L;
concat_l({#m{height = 0} = LM, [L]}, {#m{height = 0} = LR, [R]}) ->
  {concat_m(LM, LR), [concat_line(L, R)]};
concat_l({#m{last_width = 0} = LM, LC}, {RM, RC}) ->
  {concat_m(LM, RM), lists:append(lists:droplast(LC), RC)};
concat_l({LM, LC}, {RM, RC}) ->
  Indent = LM#m.last_width,
  {Lefts, LastLeft} = pop_last(LC),
  [FirstRight | Rights] = RC,
  { concat_m(LM, RM)
  , lists:append( Lefts
                , [concat_line(LastLeft, FirstRight)
                   | lists:map(fun (L) -> L#line{indent = L#line.indent + Indent} end, Rights)]
                )
  }.

-spec concat_m(#m{}, #m{}) -> #m{}.
concat_m(#m{} = L, #m{} = R) ->
  #m{ height = L#m.height + R#m.height
    , last_width = L#m.last_width + R#m.last_width
    , max_width = max(L#m.max_width, (L#m.last_width + R#m.max_width))
    }.

-spec concat_line(#line{}, #line{}) -> #line{}.
concat_line(L = #line{}, R = #line{}) ->
  #line{indent = L#line.indent + R#line.indent, content = [L#line.content, R#line.content]}.

%%
%% Flush helpers
%%

-spec flush_m(#m{}) -> #m{}.
flush_m(A) -> A#m{last_width = 0, height = A#m.height + 1}.

-spec flush_l(layout()) -> layout().
flush_l({M, C}) -> {flush_m(M), lists:append(C, [#line{}])}.

%%
%% Indent helpers
%%

-spec indent_l(layout(), integer()) -> layout().
indent_l({M, C}, I) ->
  { M#m{max_width = M#m.max_width + I, last_width = M#m.last_width + I}
  , lists:map(fun (L) -> L#line{indent = L#line.indent + I} end, C)
  }.

%%
%% Layout optimizers
%%

-spec dominates(layout(), layout()) -> boolean().
dominates({{_, LH, LW, LMW}, _}, {{_, RH, RW, RMW}, _}) ->
  LH =< RH andalso LW =< RW andalso LMW =< RMW.

-spec discard_invalid(pos_integer(), [layout(), ...]) -> [layout(), ...].
discard_invalid(_, []) -> [];
discard_invalid(W, [F | _] = Layouts) ->
  Filtered = lists:foldr( fun ({LM, _} = X, {[], {RM, _} = Y}) ->
                                case LM#m.max_width =< W of
                                  true -> {[X], Y};
                                  false ->
                                    case LM#m.max_width =< RM#m.max_width of
                                      true -> {[], X};
                                      false -> {[], Y}
                                    end
                                end;
                              ({LM, _} = X, {Acc, Y}) ->
                                case LM#m.max_width =< W of
                                  true -> {[X | Acc], Y};
                                  false -> {Acc, Y}
                                end
                          end
                        , {[], F}
                        , Layouts
                        ),
  case Filtered of
    {[], X} -> [X];
    {Xs, _} -> Xs
  end.

-spec best_layouts([layout(), ...]) -> [layout(), ...].
best_layouts(Layouts) -> pareto(Layouts).

-spec pareto([layout()]) -> [layout()].
pareto(Xs) -> pareto(Xs, []).

-spec pareto([layout()], [layout()]) -> [layout(), ...].
pareto([], Acc) -> lists:reverse(Acc);
pareto([X | Xs], []) -> pareto(Xs, [X]);
pareto([X | Xs], Acc) ->
  case any_dominates(X, Acc) of
    true -> pareto(Xs, Acc);
    false -> pareto(Xs, [X | Acc])
  end.

any_dominates(X, [Y | Ys]) -> dominates(Y, X) orelse any_dominates(X, Ys);
any_dominates(_, []) -> false.

-spec merge_all([[layout()]]) -> [layout()].
merge_all([]) -> [];
merge_all([Xs]) -> Xs;
merge_all([Xs, Ys]) -> merge(Xs, Ys);
merge_all([Xs | Rest]) -> lists:foldl(fun merge/2, Xs, Rest).

-spec merge([layout()], [layout()]) -> [layout()].
merge([], Xs) -> Xs;
merge(Xs, []) -> Xs;
merge([{MX, _} = X | Xs] = AXs, [{MY, _} = Y | Ys] = AYs) ->
  case MX < MY of
    true -> [X | merge(Xs, AYs)];
    false -> [Y | merge(AXs, Ys)]
  end.

%%
%% Generic helpers
%%

-spec foldr1(fun ((X, X) -> X), [X, ...]) -> X.
foldr1(F, Xs) ->
  lists:foldr( fun (X, null) -> X;
                   (X, Y) -> F(X, Y)
               end
             , null
             , Xs
             ).

pop_last(Xs) ->
  lists:foldr( fun (X, null) -> {[], X};
                   (X, {Acc, L}) -> {[X | Acc], L}
               end
             , null
             , Xs
             ).

%% Local variables:
%% mode: erlang
%% erlang-indent-level: 2
%% indent-tabs-mode: nil
%% fill-column: 96
%% coding: utf-8
%% End:
