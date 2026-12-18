-module(kazoo_style_tests).

-include_lib("eunit/include/eunit.hrl").

%% Format in Kazoo style and assert idempotency (second pass produces identical output).
fmt(Src) ->
  {ok, Once, _Warnings1} = tqformat:format_string(Src, kazoo),
  {ok, Twice, _Warnings2} = tqformat:format_string(Once, kazoo),
  ?assertEqual(Once, Twice),
  Once.

%% 11dcca8: a named fun keeps the space after fun
named_fun_keeps_space_test() ->
  Src =
    "f() ->\n"
    "    fun Step(0) -> ok;\n"
    "        Step(N) -> Step(N - 1)\n"
    "    end.\n",
  Out = fmt(Src),
  ?assertNotEqual(nomatch, string:find(Out, "fun Step(")),
  ?assertEqual(nomatch, string:find(Out, "funStep(")).

%% 0ce8353: andalso/orelse chains stay at one indent rather than stair-stepping
andalso_chain_single_indent_test() ->
  Src =
    "f(Alpha, Beta, Gamma, Delta) ->\n"
    "    Alpha =:= very_long_first_condition\n"
    "        andalso Beta =:= very_long_second_condition\n"
    "        andalso Gamma =:= very_long_third_condition\n"
    "        andalso Delta =:= very_long_fourth_condition.\n",
  Out = fmt(Src),
  Lines = string:split(Out, "\n", all),
  AndAlsoIndents =
    [length(Line) - length(string:trim(Line, leading))
     || Line <- Lines, string:find(string:trim(Line, leading), "andalso ") =:= string:trim(Line, leading)],
  ?assertEqual(3, length(AndAlsoIndents)),
  ?assertEqual(1, length(lists:usort(AndAlsoIndents))).

%% 0e031f2: comments above an operand stay on their own lines (not glued after = / orelse)
comment_above_operand_stays_on_own_line_test() ->
  Src =
    "f(A, B) ->\n"
    "    X =\n"
    "        %% explain rhs\n"
    "        A + B,\n"
    "    X.\n",
  Out = fmt(Src),
  ?assertEqual(nomatch, string:find(Out, "= %")),
  ?assertNotEqual(nomatch, string:find(Out, "%% explain rhs\n")).

%% 1f83c74: a trail on an earlier grouping member keeps the one-line `case X of` layout
case_expr_trailing_comment_keeps_one_line_test() ->
  Src =
    "f(X) ->\n"
    "    case X of % check X\n"
    "        ok -> 1;\n"
    "        error -> 2\n"
    "    end.\n",
  Out = fmt(Src),
  ?assertNotEqual(nomatch, string:find(Out, "case X of % check X\n")).

%% ef3dc7d: end-of-line comments stay attached to the code they follow
eol_comment_stays_on_followed_code_test() ->
  Src =
    "f(A, B) ->\n"
    "    [A % first item\n"
    "    ,B % second item\n"
    "    ].\n",
  Out = fmt(Src),
  ?assertNotEqual(nomatch, string:find(Out, "[A % first item\n")),
  ?assertNotEqual(nomatch, string:find(Out, ",B % second item\n")).

%% a7e49a8: comments above a comma-first item go above its line, not between `,` and item
comment_above_comma_first_item_test() ->
  Src =
    "-export([foo/0\n"
    "        %% bar export\n"
    "        ,bar/0\n"
    "        ]).\n",
  Out = fmt(Src),
  ?assertEqual(nomatch, string:find(Out, ", %")),
  ?assertNotEqual(nomatch, string:find(Out, "%% bar export\n")),
  ?assertNotEqual(nomatch, string:find(Out, ",bar/0")).

%% 250e6fd: a multi-line list tail `| T` is its own part and idempotent across passes
multiline_list_tail_idempotent_test() ->
  Src =
    "f(Tail) ->\n"
    "    [very_long_first_element_name_here\n"
    "    ,very_long_second_element_name_here\n"
    "    ,very_long_third_element_name_here\n"
    "    | Tail\n"
    "    ].\n",
  Out = fmt(Src),
  ?assertNotEqual(nomatch, string:find(Out, "\n    | Tail\n")).

%% ed59ea1: large lists format cleanly in-process without excessive memory/process overhead
large_list_formats_cleanly_test() ->
  Items = string:join([integer_to_list(I) || I <- lists:seq(1, 500)], ", "),
  Src = "f() -> [" ++ Items ++ "].\n",
  Out = fmt(Src),
  ?assertNotEqual(nomatch, string:find(Out, "500")).

%% trailing comments on fun expressions in lists must be preserved
trailing_comment_on_fun_ref_test() ->
  Src =
    "f() ->\n"
    "    [fun a/0\n"
    "    ,fun b/0 % local fun note\n"
    "    ,fun m:f/1 % remote fun note\n"
    "    ].\n",
  Out = fmt(Src),
  ?assertNotEqual(nomatch, string:find(Out, "fun b/0 % local fun note")),
  ?assertNotEqual(nomatch, string:find(Out, "fun m:f/1 % remote fun note")).

trailing_comment_on_anon_fun_test() ->
  Src =
    "f() ->\n"
    "    [fun(_) -> true end % bool mock\n"
    "    ,fun(_) -> ok end % ok mock\n"
    "    ].\n",
  Out = fmt(Src),
  ?assertNotEqual(nomatch, string:find(Out, "% bool mock")),
  ?assertNotEqual(nomatch, string:find(Out, "% ok mock")).

%% comments attached to a cons node (item followed by | Tail) must be preserved
comment_before_cons_item_test() ->
  Src =
    "f(Tail) ->\n"
    "    [a\n"
    "    , %% section header\n"
    "     b\n"
    "     | Tail\n"
    "    ].\n",
  Out = fmt(Src),
  ?assertNotEqual(nomatch, string:find(Out, "%% section header")),
  ?assertNotEqual(nomatch, string:find(Out, "| Tail")).
