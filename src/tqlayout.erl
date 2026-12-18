-module(tqlayout).

%% API
-export([layout/1, layout/2, prepare/2]).

%%==============================================================================================
%% API
%%==============================================================================================

-spec layout(erlfmt_parse:abstract_form()) -> tqpp:document().
layout(Form) -> layout(Form, truqu).

-spec layout(erlfmt_parse:abstract_form(), tqformat_cli:style()) -> tqpp:document().
layout(Form, Style) ->
  put(tqformat_style, Style),
  try
    Form1 =
      case Style of
        kazoo -> fix_inline_pre_comments(sink_tree(Form));
        _ -> Form
      end,
    do_layout(Form1)
  after
    erase(tqformat_style)
  end.

-spec prepare(erlfmt_parse:abstract_form(), tqformat_cli:style()) -> erlfmt_parse:abstract_form().
prepare(Form, kazoo) -> fix_inline_pre_comments(sink_tree(Form));
prepare(Form, _) -> Form.

style() ->
  case get(tqformat_style) of
    kazoo -> kazoo;
    _ -> truqu
  end.

indent_size() ->
  case style() of
    kazoo -> 4;
    truqu -> 2
  end.

do_layout({function, Meta, Clauses}) ->
  ClausesDoc =
    case style() of
      kazoo -> layout_fun_clauses(Clauses);
      truqu -> tqpp:cat(layout_clauses(Clauses), tqpp:t("."))
    end,
  add_comments(true, Meta, ClausesDoc);
do_layout({attribute, Meta, Name, no_parens}) ->
  add_comments(true, Meta, tqpp:cat([tqpp:t("-"), layout_expr(Name), tqpp:t(".")]));
do_layout({attribute, Meta, Name, []}) ->
  add_comments(true, Meta, tqpp:cat([tqpp:t("-"), layout_expr(Name), tqpp:t(".")]));
do_layout({attribute, Meta, {atom, _, RawName} = Name, [Value]}) when
    RawName =:= opaque;
    RawName =:= type ->
  FName = layout_expr(Name),
  FValue = layout_expr(Value),
  Doc = tqpp:cat([tqpp:t("-"), FName, tqpp:t(" "), FValue, tqpp:t(".")]),
  add_comments(true, Meta, Doc);
do_layout({attribute, Meta, {atom, _, RawName}, [Value]}) when
    RawName =:= spec;
    RawName =:= callback ->
  AttrNameS = atom_to_list(RawName),
  AttrName = tqpp:cat([tqpp:t("-"), tqpp:t(AttrNameS), tqpp:t(" ")]),
  {spec, _, FName, Clauses} = Value,
  Doc = layout_spec(string:length(AttrNameS) + 2, AttrName, FName, Clauses),
  add_comments(true, Meta, Doc);
do_layout({attribute, Meta, {atom, _, RawName} = Name, [{list, ListMeta, Values}]}) when
    RawName =:= export;
    RawName =:= export_type ->
  ListDoc =
    case style() of
      kazoo -> layout_export_list(ListMeta, Values);
      truqu -> container(Values, tqpp:t("["), tqpp:t("]"))
    end,
  Doc = tqpp:cat([tqpp:t("-"), layout_expr(Name), tqpp:t("("), ListDoc, tqpp:t(").")]),
  add_comments(true, Meta, Doc);
do_layout({attribute, Meta, Name, Values}) ->
  Doc = tqpp:cat([tqpp:t("-"), layout_expr(Name), call(Values), tqpp:t(".")]),
  add_comments(true, Meta, Doc);
do_layout({shebang, Meta, String}) ->
  case erlfmt_scan:get_anno(post_comments, Meta, []) of
    [] -> tqpp:t(String);
    Post -> tqpp:vcat(tqpp:t(String), stack_comments(Post))
  end;
do_layout(Expr) ->
  Meta = element(2, Expr),
  Doc = do_layout_expr(Expr),
  case maps:get(dot, Meta, false) of
    true -> add_comments(false, Meta, tqpp:cat(Doc, tqpp:t(".")));
    false -> add_comments(false, Meta, Doc)
  end.

%%==============================================================================================
%% Dealing with expressions
%%==============================================================================================

-spec layout_expr(erlfmt_parse:abstract_expr()) -> tqpp:document().
layout_expr(Expr) when is_tuple(Expr) ->
  Meta = element(2, Expr),
  Doc = do_layout_expr(Expr),
  add_comments(false, Meta, maybe_wrap_in_parens(Meta, Doc));
layout_expr(Expr) -> do_layout_expr(Expr).

do_layout_expr({string, Meta, _}) -> tqpp:t(erlfmt_scan:get_anno(text, Meta));
do_layout_expr({char, #{text := "$ "}, $\s}) -> tqpp:t("$\\s");
do_layout_expr({Atomic, Meta, _Value}) when
    Atomic =:= integer;
    Atomic =:= float;
    Atomic =:= char;
    Atomic =:= atom;
    Atomic =:= var ->
  tqpp:t(erlfmt_scan:get_anno(text, Meta));
do_layout_expr({remote, _, Left, Right}) ->
  tqpp:cat([layout_expr(Left), tqpp:t(":"), layout_expr(Right)]);
do_layout_expr({concat, _, Values}) -> layout_concat(Values);
do_layout_expr({clause, _, Head, Guards, Body}) -> layout_clause(Head, Guards, Body);
do_layout_expr({call, _, Name, Args}) -> tqpp:cat(layout_expr(Name), call(Args));
do_layout_expr({list, _, Values}) ->
  case style() =:= kazoo andalso items_multiline(Values) andalso not lists:any(fun has_comments/1, Values) of
    true -> container_vertical(Values, tqpp:t("["), tqpp:t("]"));
    false -> container(Values, tqpp:t("["), tqpp:t("]"))
  end;
do_layout_expr({tuple, _, Values}) ->
  case style() =:= kazoo andalso items_multiline(Values) andalso not lists:any(fun has_comments/1, Values) of
    true -> container_vertical(Values, tqpp:t("{"), tqpp:t("}"));
    false -> container(Values, tqpp:t("{"), tqpp:t("}"))
  end;
do_layout_expr({op, _Meta, Op, Expr}) -> layout_unary_op(Op, Expr);
do_layout_expr({op, _Meta, Op, Left, Right}) -> layout_binary_op(Op, Left, Right);
do_layout_expr({'case', _, Expr, Clauses}) ->
  Prefix =
    case style() of
      kazoo ->
        tqpp:grouping(tqpp:t(" "), [{0, tqpp:hsep([tqpp:t("case"), layout_expr(Expr)])}, {0, tqpp:t("of")}]);
      truqu -> surround_block(tqpp:t("case"), layout_expr(Expr), tqpp:t("of"))
    end,
  vsurround_block(Prefix, layout_clauses(Clauses), tqpp:t("end"));
do_layout_expr({cons, _, Head, Tail}) ->
  HeadD = layout_expr(Head),
  TailD = tqpp:hsep([tqpp:t("|"), layout_expr(Tail)]),
  case style() =:= kazoo andalso has_comments(Head) of
    true -> tqpp:vcat(HeadD, TailD);
    false -> tqpp:sep([HeadD, TailD])
  end;
do_layout_expr({'fun', _, Expr}) -> layout_fun_expr(Expr);
do_layout_expr({args, _, Values}) -> call(Values);
do_layout_expr({guard_or, _, Guards}) -> layout_guard(tqpp:t(";"), Guards);
do_layout_expr({guard_and, _, Guards}) -> layout_guard(tqpp:t(","), Guards);
do_layout_expr({record_field, _, Key}) -> layout_expr(Key);
do_layout_expr({record_field, _, Key, Value}) -> layout_field("=", Key, Value);
do_layout_expr({record_field, _, Expr, Name, Key}) ->
  tqpp:cat([layout_expr(Expr), tqpp:t("#"), layout_expr(Name), tqpp:t("."), layout_expr(Key)]);
do_layout_expr({record_index, _, Name, Key}) ->
  tqpp:cat([tqpp:t("#"), layout_expr(Name), tqpp:t("."), layout_expr(Key)]);
do_layout_expr({record, Meta, Name, Values}) ->
  tqpp:cat([tqpp:t("#"), layout_expr(Name), container_o_preserve(Meta, Values, tqpp:t("{"), tqpp:t("}"))]);
do_layout_expr({record, Meta, Expr, Name, Values}) ->
  tqpp:cat([ layout_expr(Expr)
           , tqpp:t("#")
           , layout_expr(Name)
           , container_o_preserve(Meta, Values, tqpp:t("{"), tqpp:t("}"))
           ]);
do_layout_expr({bin, _, [Arg]}) when element(1, Arg) =/= comment ->
  case style() =:= kazoo andalso not has_comments(Arg) of
    true -> tqpp:cat([tqpp:t("<<"), layout_expr(Arg), tqpp:t(">>")]);
    false -> tqpp:cat([tqpp:t("<"), container_o([Arg], tqpp:t("<"), tqpp:t(">>"), -1)])
  end;
do_layout_expr({bin, _, Values}) ->
  tqpp:cat([tqpp:t("<"), container_o(Values, tqpp:t("<"), tqpp:t(">>"), -1)]);
do_layout_expr({'...', _}) -> tqpp:t("...");
do_layout_expr({'try', _, Exprs, OfClauses, CatchClauses, After}) ->
  layout_try_expr(Exprs, OfClauses, CatchClauses, After);
do_layout_expr({'catch', _, Exprs}) ->
  Exprs1 = lists:map(fun layout_expr/1, Exprs),
  tqpp:concat_with(fun (A, B) -> tqpp:cat([A, tqpp:t(":"), B]) end, Exprs1);
do_layout_expr({'receive', _, {clauses, _, Clauses}}) ->
  vsurround_block(tqpp:t("receive"), layout_clauses(Clauses), tqpp:t("end"));
do_layout_expr({'receive', _, Clauses}) when is_list(Clauses) ->
  vsurround_block(tqpp:t("receive"), layout_clauses(Clauses), tqpp:t("end"));
do_layout_expr({'receive', _, empty, {after_clause, _, AfterE, AfterB}}) ->
  After = layout_receive_expr("receive after", AfterE, AfterB),
  End = tqpp:t("end"),
  tqpp:sep([After, End]);
do_layout_expr({'receive', _, {clauses, _, Clauses}, {after_clause, _, AfterE, AfterB}}) ->
  After = layout_receive_expr("after", AfterE, AfterB),
  Head = vbefore_block(tqpp:t("receive"), layout_clauses(Clauses)),
  End = tqpp:t("end"),
  case style() of
    kazoo -> tqpp:vcat([Head, After, End]);
    truqu -> tqpp:sep([Head, After, End])
  end;
do_layout_expr({'receive', _, [], AfterE, AfterB}) ->
  After = layout_receive_expr("receive after", AfterE, AfterB),
  End = tqpp:t("end"),
  tqpp:sep([After, End]);
do_layout_expr({'receive', _, Clauses, AfterE, AfterB}) ->
  After = layout_receive_expr("after", AfterE, AfterB),
  Head = vbefore_block(tqpp:t("receive"), layout_clauses(Clauses)),
  End = tqpp:t("end"),
  case style() of
    kazoo -> tqpp:vcat([Head, After, End]);
    truqu -> tqpp:sep([Head, After, End])
  end;
do_layout_expr({'if', _, Clauses}) ->
  ClausesD = layout_clauses(Clauses),
  case last_clause_has_trail(Clauses) of
    true -> vsurround_block(tqpp:t("if"), ClausesD, tqpp:t("end"));
    false -> surround_block(tqpp:t("if"), ClausesD, tqpp:t("end"))
  end;
do_layout_expr({map, Meta, Values}) ->
  tqpp:cat(tqpp:t("#"), container_o_preserve(Meta, Values, tqpp:t("{"), tqpp:t("}")));
do_layout_expr({map, Meta, Expr, Values}) ->
  tqpp:cat([layout_expr(Expr), tqpp:t("#"), container_o_preserve(Meta, Values, tqpp:t("{"), tqpp:t("}"))]);
do_layout_expr({map_field_assoc, _, Key, Value}) -> layout_field("=>", Key, Value);
do_layout_expr({map_field_exact, _, Key, Value}) -> layout_field(":=", Key, Value);
do_layout_expr({block, _, Exprs}) ->
  surround_block(tqpp:t("begin"), layout_block(Exprs), tqpp:t("end"));
do_layout_expr({macro_call, _, Name, none}) -> tqpp:cat(tqpp:t("?"), layout_expr(Name));
do_layout_expr({macro_call, _, Name, Args}) ->
  tqpp:cat([tqpp:t("?"), layout_expr(Name), call(Args)]);
do_layout_expr({bin_element, _, Expr, Size, Types}) -> layout_bin_element(Expr, Size, Types);
do_layout_expr({bin_size, _, Left, Right}) ->
  tqpp:cat([layout_expr(Left), tqpp:t("*"), layout_expr(Right)]);
do_layout_expr({lc, _, Exprs, Quals}) -> layout_l_comprehension(Exprs, Quals);
do_layout_expr({bc, _, Exprs, Quals}) -> layout_b_comprehension(Exprs, Quals);
do_layout_expr({mc, _, Exprs, Quals}) -> layout_m_comprehension(Exprs, Quals);
do_layout_expr({generate, _, Op, Left, Right}) -> layout_op_top(atom_to_list(Op), Left, Right);
do_layout_expr({generate, _, Left, Right}) -> layout_op_top("<-", Left, Right);
do_layout_expr({b_generate, _, Op, Left, Right}) -> layout_op_top(atom_to_list(Op), Left, Right);
do_layout_expr({b_generate, _, Left, Right}) -> layout_op_top("<=", Left, Right);
do_layout_expr({m_generate, _, Op, Left, Right}) -> layout_op_top(atom_to_list(Op), Left, Right);
do_layout_expr({m_generate, _, Left, Right}) -> layout_op_top("<-", Left, Right);
do_layout_expr({exprs, _, Exprs}) -> layout_block(Exprs);
do_layout_expr({body, _, Exprs}) -> layout_block(Exprs);
do_layout_expr({zip, _, Generators}) ->
  tqpp:concat_with(fun (A, B) -> tqpp:hsep([A, tqpp:t("&&"), B]) end, lists:map(fun layout_expr/1, Generators));
do_layout_expr({sigil, _, Prefix, Content, Suffix}) ->
  tqpp:cat([tqpp:t("~"), layout_expr(Prefix), layout_expr(Content), layout_expr(Suffix)]);
do_layout_expr({'maybe', _, Exprs}) ->
  surround_block(tqpp:t("maybe"), layout_block(Exprs), tqpp:t("end"));
do_layout_expr({'maybe', _, Exprs, ElseClauses}) ->
  Head = before_block(tqpp:t("maybe"), layout_block(Exprs)),
  Else = before_block(tqpp:t("else"), layout_clauses(ElseClauses)),
  tqpp:sep([Head, Else, tqpp:t("end")]);
do_layout_expr({maybe_match, _, Left, Right}) -> layout_op_top("?=", Left, Right);
do_layout_expr({shebang, _, String}) -> tqpp:t(String);
do_layout_expr({comment, _, _} = E) -> layout_comment(E);
do_layout_expr(Expr) -> throw({unsupported, Expr}).

layout_concat(Values) -> tqpp:vcat(lists:map(fun layout_expr/1, Values)).

%%==============================================================================================
%% Dealing with various common structures
%%==============================================================================================

layout_l_comprehension(Exprs, Quals) ->
  layout_comprehension(Exprs, Quals, tqpp:t("["), tqpp:t("]")).

layout_b_comprehension(Exprs, Quals) ->
  tqpp:cat([tqpp:t("<"), layout_comprehension(Exprs, Quals, tqpp:t("<"), tqpp:t(">>"))]).

layout_m_comprehension(Exprs, Quals) ->
  tqpp:cat([tqpp:t("#"), layout_comprehension(Exprs, Quals, tqpp:t("{"), tqpp:t("}"))]).

layout_comprehension(Exprs, Quals, Before, After) ->
  ExprD =
    case Exprs of
      [Single] -> layout_expr(Single);
      List when is_list(List) ->
        tqpp:concat_with(fun (A, B) -> tqpp:cat([A, tqpp:t(", "), B]) end, lists:map(fun layout_expr/1, List));
      Single -> layout_expr(Single)
    end,
  ExprsD = comprehension_items(Quals),
  Vert =
    case style() of
      kazoo ->
        tqpp:vcat([tqpp:cat(Before, ExprD), tqpp:indent(1, kazoo_qualifiers(Quals, ExprsD)), After]);
      truqu ->
        tqpp:alt( tqpp:vcat(tqpp:cat([Before, tqpp:t(" "), ExprD, tqpp:t(" "), ExprsD]), After)
                , tqpp:vcat([tqpp:cat([Before, tqpp:t(" "), ExprD]), tqpp:indent(2, ExprsD), After])
                )
    end,
  Flat = tqpp:cat([Before, ExprD, tqpp:t(" "), ExprsD, After]),
  case {style(), Quals} of
    %% Kazoo style: more than one qualifier always gets one per line.
    {kazoo, [_, _ | _]} -> Vert;
    _ -> tqpp:flat_alt(Flat, Vert)
  end.

%% One qualifier per line: "|| Gen", then comma-first filters/generators.
kazoo_qualifiers([Q | Qs], _Fallback) ->
  tqpp:vcat([kazoo_prefixed("|| ", Q) | [kazoo_prefixed(",", D) || D <- Qs]]);
kazoo_qualifiers([], Fallback) -> Fallback.

comprehension_items([X | Xs]) ->
  tqpp:cat( tqpp:t("|")
          , tqpp:grouping( tqpp:empty()
                         , [{0, tqpp:cat(tqpp:t("| "), layout_expr(X))}
                            | [{0, tqpp:cat(tqpp:t(", "), layout_expr(D))} || D <- Xs]]
                         )
          ).

layout_receive_expr(Keyword, AfterE, AfterB) ->
  E = layout_expr(AfterE),
  B = layout_block(AfterB),
  Head = surround_block(tqpp:t(Keyword), E, tqpp:t("->")),
  before_block(Head, B).

layout_field(Op, Key, Value) ->
  KeyD = tqpp:hsep([layout_expr(Key), tqpp:t(Op)]),
  {HasPre, ValueD} = layout_container_item_info(Value),
  Broken = tqpp:grouping(tqpp:t(" "), [{0, KeyD}, {indent_size(), ValueD}]),
  case style() =:= kazoo andalso HasPre of
    %% "Key = %% comment" would put the comment on the key's line
    true -> Broken;
    false -> tqpp:alt(Broken, tqpp:hsep([KeyD, ValueD]))
  end.

layout_fun_expr({function, Meta, Name, Arity}) ->
  add_comments(false, Meta, tqpp:cat([tqpp:t("fun "), layout_expr(Name), tqpp:t("/"), layout_expr(Arity)]));
layout_fun_expr({function, Meta, Mod, Name, Arity}) ->
  Doc = tqpp:cat([ tqpp:t("fun ")
                 , layout_expr(Mod)
                 , tqpp:t(":")
                 , layout_expr(Name)
                 , tqpp:t("/")
                 , layout_expr(Arity)
                 ]),
  add_comments(false, Meta, Doc);
layout_fun_expr({clauses, Meta, Clauses} = Wrapped) ->
  ClausesD = layout_clauses(Clauses),
  FunD =
    case {style(), Clauses} of
      %% a named fun: "fun Name(...)", the name is not glued to the keyword
      {kazoo, [{clause, _, {call, _, _, _}, _, _} | _]} -> tqpp:hsep([tqpp:t("fun"), ClausesD]);
      {kazoo, _} -> tqpp:cat(tqpp:t("fun"), ClausesD);
      {truqu, _} -> tqpp:hsep([tqpp:t("fun"), ClausesD])
    end,
  Doc =
    case {style(), last_clause_has_trail(Wrapped)} of
      {kazoo, true} -> tqpp:vcat(FunD, tqpp:t("end"));
      _ -> tqpp:sep([FunD, tqpp:t("end")])
    end,
  add_comments(false, Meta, Doc);
layout_fun_expr(type) -> tqpp:t(fun_type_kw() ++ "()");
layout_fun_expr({type, Meta, Args, Result}) ->
  ArgsD = layout_expr(Args),
  ResultD = layout_expr(Result),
  add_comments(false, Meta, tqpp:cat([tqpp:t(fun_type_kw() ++ "("), ArgsD, tqpp:t(" -> "), ResultD, tqpp:t(")")]));
layout_fun_expr(Expr) -> throw({unsupported, Expr}).

%% Kazoo style writes fun types as fun(...); truqu style keeps the space.
fun_type_kw() ->
  case style() of
    kazoo -> "fun";
    truqu -> "fun "
  end.

layout_try_expr(Exprs, OfClauses, CatchClauses, AfterE) ->
  Head = layout_try(Exprs, OfClauses),
  Catch = layout_catch(CatchClauses),
  After = layout_after(AfterE),
  Clauses = Catch ++ After,
  case style() of
    kazoo -> tqpp:vcat([Head | Clauses] ++ [tqpp:t("end")]);
    truqu -> tqpp:sep([Head | Clauses] ++ [tqpp:t("end")])
  end.

layout_try(Exprs, none) -> before_block(tqpp:t("try"), layout_block(Exprs));
layout_try(Exprs, empty) -> before_block(tqpp:t("try"), layout_block(Exprs));
layout_try(Exprs, []) -> before_block(tqpp:t("try"), layout_block(Exprs));
layout_try(Exprs, OfClauses) ->
  Body = layout_block(Exprs),
  vbefore_block(surround_block(tqpp:t("try"), Body, tqpp:t("of")), layout_clauses(OfClauses)).

layout_catch(none) -> [];
layout_catch(empty) -> [];
layout_catch([]) -> [];
layout_catch(Clauses) -> [vbefore_block(tqpp:t("catch"), layout_clauses(Clauses))].

layout_after(none) -> [];
layout_after(empty) -> [];
layout_after([]) -> [];
layout_after(Exprs) -> [vbefore_block(tqpp:t("after"), layout_block(Exprs))].

-spec call([any()]) -> tqpp:document().
call(Args) ->
  case style() =:= kazoo andalso items_multiline(Args) andalso not lists:any(fun has_comments/1, Args) of
    true -> container_vertical(Args, tqpp:t("("), tqpp:t(")"));
    false -> container(Args, tqpp:t("("), tqpp:t(")"))
  end.

container([{comment, _, _}] = Args, L, R) -> container_o(Args, L, R);
container([Arg], L, R) ->
  case has_comments(Arg) of
    true -> container_o([Arg], L, R);
    false -> tqpp:cat([L, layout_expr(Arg), R])
  end;
container(Xs, L, R) -> container_o(Xs, L, R).

has_comments({'fun', Meta, Inner}) ->
  (is_map(Meta) andalso
   (erlfmt_scan:get_anno(pre_comments, Meta, []) =/= [] orelse
    erlfmt_scan:get_anno(post_comments, Meta, []) =/= [])) orelse
  has_comments(Inner);
has_comments(E) when is_tuple(E), tuple_size(E) >= 2 ->
  Meta = element(2, E),
  is_map(Meta) andalso
    (erlfmt_scan:get_anno(pre_comments, Meta, []) =/= [] orelse
     erlfmt_scan:get_anno(post_comments, Meta, []) =/= []);
has_comments(_) -> false.

container_o(Xs, L, R) -> container_o(Xs, L, R, 0).

container_o_preserve(_Meta, Values, L, R) ->
  case style() =:= kazoo andalso items_multiline(Values) andalso not lists:any(fun has_comments/1, Values) of
    true -> container_vertical(Values, L, R);
    false -> container_o(Values, L, R)
  end.

%% Kazoo style: a container that was written across several lines stays vertical,
%% with comma-first items. Items are never collapsed onto one line.
container_vertical([], L, R) -> tqpp:cat(L, R);
container_vertical(Values, L, R) ->
  [{item, First} | Rest] = lists:flatmap(fun container_part/1, Values),
  Lines = [tqpp:cat(L, First) | [container_line(P) || P <- Rest]],
  tqpp:vcat(Lines ++ [R]).

%% [A, B | C] is parsed as [A, {cons, B, C}]: the tail goes on its own line.
container_part({cons, _, Head, Tail}) ->
  [{item, layout_expr(Head)}, {tail, layout_expr(Tail)}];
container_part(E) -> [{item, layout_expr(E)}].

container_line({item, D}) -> tqpp:cat(tqpp:t(","), D);
container_line({tail, D}) -> tqpp:cat(tqpp:t("| "), D).

items_multiline([First | Rest]) when Rest =/= [] ->
  Last = lists:last(Rest),
  case is_tuple(First) andalso tuple_size(First) >= 2 andalso is_map(element(2, First)) andalso
       is_tuple(Last) andalso tuple_size(Last) >= 2 andalso is_map(element(2, Last)) of
    true ->
      erlfmt_scan:get_inner_line(element(2, First)) =/= erlfmt_scan:get_inner_line(element(2, Last));
    false -> false
  end;
items_multiline(_) -> false.

layout_export_list(_ListMeta, []) -> tqpp:t("[]");
layout_export_list(_ListMeta, Values) ->
  Groups = group_exports(Values),
  case Groups of
    [Only] when is_list(Only) ->
      case lists:any(fun has_comments/1, Only) of
        false -> tqpp:cat([tqpp:t("["), layout_export_group(Only), tqpp:t("]")]);
        true -> layout_export_vertical(Groups)
      end;
    _ -> layout_export_vertical(Groups)
  end.

layout_export_vertical([First | Rest]) ->
  Head = tqpp:cat(tqpp:t("["), layout_export_group(First)),
  Tail = [layout_export_rest(G) || G <- Rest],
  tqpp:vcat([Head] ++ Tail ++ [tqpp:t("]")]).

group_exports([]) -> [];
group_exports([{comment, _, _} = C | Rest]) ->
  [{comment, C} | group_exports(Rest)];
group_exports([E | Rest]) ->
  case has_comments(E) orelse export_name(E) of
    true -> [[E] | group_exports(Rest)];
    none -> [[E] | group_exports(Rest)];
    Name ->
      {Same, Others} = take_same_export(Name, Rest, [E]),
      [Same | group_exports(Others)]
  end.

take_same_export(Name, [E | Rest], Acc) ->
  case not has_comments(E) andalso export_name(E) =:= Name of
    true -> take_same_export(Name, Rest, [E | Acc]);
    false -> {lists:reverse(Acc), [E | Rest]}
  end;
take_same_export(_Name, [], Acc) ->
  {lists:reverse(Acc), []}.

export_name({op, _, '/', {atom, _, Name}, {integer, _, _}}) -> Name;
export_name(_) -> none.

layout_export_group({comment, C}) -> layout_comment(C);
layout_export_group(Es) ->
  tqpp:concat_with(fun (A, B) -> tqpp:cat([A, tqpp:t(", "), B]) end, [layout_expr(E) || E <- Es]).

layout_export_rest({comment, C}) -> tqpp:cat(tqpp:t(" "), layout_comment(C));
%% a commented export is a group of its own: its comments go above its ",name/arity" line
layout_export_rest([E]) ->
  {Pre, Doc} = split_pre_comments(E),
  prefixed(",", Pre, Doc);
layout_export_rest(Es) -> tqpp:cat(tqpp:t(","), layout_export_group(Es)).

container_o([], L, R, _) -> tqpp:cat(L, R);
container_o([X], L, R, I) ->
  {ForceVert, X0} = layout_first_container_expr(X),
  case ForceVert of
    true -> tqpp:vcat(tqpp:cat(L, X0), tqpp:indent(I, R));
    false ->
      First =
        case style() of
          kazoo -> {0, tqpp:cat(L, X0)};
          truqu -> {fa, tqpp:cat(L, X0), tqpp:hsep([L, X0])}
        end,
      tqpp:grouping(tqpp:empty(), [First, {I, R}])
  end;
container_o([X | Xs], L, R, I) ->
  {ForceVert0, X0} = layout_first_container_expr(X),
  Parts =
    case style() of
      kazoo -> lists:flatmap(fun cons_parts/1, Xs);
      truqu -> Xs
    end,
  Items = lists:map(fun layout_other_container_expr/1, Parts),
  case ForceVert0 orelse lists:any(element(1, _), Items) of
    true ->
      TheItems = lists:map(fun ({_, {fa, _, E}}) -> E; ({_, {_, E}}) -> E end, Items),
      Head =
        case style() of
          kazoo -> tqpp:cat(L, X0);
          truqu -> tqpp:hsep([L, X0])
        end,
      tqpp:vcat([Head] ++ TheItems ++ [tqpp:indent(I, R)]);
    false ->
      TheItems = lists:map(fun ({_, E}) -> E end, Items),
      First =
        case style() of
          kazoo -> {0, tqpp:cat(L, X0)};
          truqu -> {fa, tqpp:cat(L, X0), tqpp:hsep([L, X0])}
        end,
      tqpp:grouping(tqpp:empty(), [First | TheItems] ++ [{I, R}])
  end.

%% Kazoo style: [A, B | C] is parsed as [A, {cons, B, C}]; the tail is its own part, "| C",
%% as container_vertical/3 lays it out.
cons_parts({cons, Meta, Head, Tail}) ->
  Pre = erlfmt_scan:get_anno(pre_comments, Meta, []),
  Post = erlfmt_scan:get_anno(post_comments, Meta, []),
  [prepend_pre_comments(Pre, Head), {tail, append_post_comments(Post, Tail)}];
cons_parts(X) -> [X].

append_post_comments([], Node) -> Node;
append_post_comments(Comments, Node) ->
  Meta = element(2, Node),
  Post = erlfmt_scan:get_anno(post_comments, Meta, []),
  setelement(2, Node, maps:put(post_comments, Post ++ Comments, Meta)).

layout_first_container_expr({comment, _, _} = E) -> {true, layout_comment(E)};
layout_first_container_expr(E) -> {has_comments(E), layout_container_item(E)}.

layout_other_container_expr({comment, _, _} = E) ->
  Pad =
    case style() of
      kazoo -> " ";
      truqu -> "  "
    end,
  {true, {0, tqpp:cat(tqpp:t(Pad), layout_comment(E))}};
layout_other_container_expr({tail, Tail}) ->
  {Pre, Doc} = split_pre_comments(Tail),
  {has_comments(Tail), {fa, tqpp:cat(tqpp:t(" | "), Doc), prefixed("| ", Pre, Doc)}};
layout_other_container_expr(E) ->
  {_, Doc} = layout_container_item_info(E),
  Item =
    case style() of
      kazoo ->
        %% comments on lines of their own go above the ",item" line, not between , and item
        {Pre, Bare} = split_pre_comments(E),
        {fa, tqpp:cat(tqpp:t(", "), Doc), prefixed(",", Pre, Bare)};
      truqu -> {0, tqpp:cat(tqpp:t(", "), Doc)}
    end,
  {has_comments(E), Item}.

kazoo_prefixed(Prefix, E) ->
  {Pre, Doc} = split_pre_comments(E),
  prefixed(Prefix, Pre, Doc).

%% Kazoo style: "Prefix Doc", with comments of their own above it, aligned with Doc.
prefixed(Prefix, [], Doc) -> tqpp:cat(tqpp:t(Prefix), Doc);
prefixed(Prefix, Pre, Doc) ->
  tqpp:vcat(tqpp:indent(string:length(Prefix), stack_comments(Pre)), tqpp:cat(tqpp:t(Prefix), Doc)).

layout_container_item(E) ->
  {_, Doc} = layout_container_item_info(E),
  Doc.

layout_container_item_info(E) when is_tuple(E), tuple_size(E) >= 2 ->
  case style() of
    kazoo ->
      Meta1 = move_same_line_pre_to_post(element(2, E)),
      HasPre = erlfmt_scan:get_anno(pre_comments, Meta1, []) =/= [],
      {HasPre, layout_expr(setelement(2, E, Meta1))};
    truqu -> {false, layout_expr(E)}
  end;
layout_container_item_info(E) -> {false, layout_expr(E)}.

move_same_line_pre_to_post(Meta) ->
  RStart = erlfmt_scan:get_inner_line(Meta),
  Pre = erlfmt_scan:get_anno(pre_comments, Meta, []),
  {SamePre, RealPre} = lists:partition(fun ({_, #{end_location := {CL, _}}, _}) -> CL =:= RStart end, Pre),
  case SamePre of
    [] -> Meta;
    _ ->
      Post = erlfmt_scan:get_anno(post_comments, Meta, []),
      maps:put(post_comments, SamePre ++ Post, maps:put(pre_comments, RealPre, Meta))
  end.

surround_block(Prefix, Entries, Suffix) ->
  tqpp:grouping(tqpp:t(" "), [{0, Prefix}, {indent_size(), Entries}, {0, Suffix}]).

before_block(Prefix, Entries) -> tqpp:grouping(tqpp:t(" "), [{0, Prefix}, {indent_size(), Entries}]).

vsurround_block(Prefix, Entries, Suffix) ->
  case style() of
    kazoo -> tqpp:vcat([Prefix, tqpp:indent(indent_size(), Entries), Suffix]);
    truqu -> surround_block(Prefix, Entries, Suffix)
  end.

vbefore_block(Prefix, Entries) ->
  case style() of
    kazoo -> tqpp:vcat([Prefix, tqpp:indent(indent_size(), Entries)]);
    truqu -> before_block(Prefix, Entries)
  end.

layout_unary_op(Op, Expr) when
    Op =:= 'not';
    Op =:= 'bnot';
    Op =:= 'catch' ->
  tqpp:hsep([tqpp:t(atom_to_list(Op)), layout_expr(Expr)]);
layout_unary_op(Op, Expr) -> tqpp:cat(tqpp:t(atom_to_list(Op)), layout_expr(Expr)).

layout_binary_op(Op, Left, Right) when
    Op =:= '=';
    Op =:= '::' ->
  layout_op_top(atom_to_list(Op), Left, Right);
layout_binary_op('/', {atom, _, _} = Left, {integer, _, _} = Right) ->
  tqpp:cat([layout_expr(Left), tqpp:t("/"), layout_expr(Right)]);
layout_binary_op('|', Left, Right) -> layout_union([layout_container_item(Left)], Right);
layout_binary_op('..', Left, Right) ->
  tqpp:cat([layout_expr(Left), tqpp:t(".."), layout_expr(Right)]);
layout_binary_op(Op, Left, Right) when
    Op =:= 'andalso';
    Op =:= 'orelse' ->
  OpD = tqpp:t(atom_to_list(Op)),
  case style() of
    kazoo ->
      [{_, First} | Rest] = bool_chain(Op, [{#{}, Left}], Right),
      Branches = [tqpp:indent(indent_size(), operand_tail(OpD, Meta, B)) || {Meta, B} <- Rest],
      Post = lists:append([erlfmt_scan:get_anno(post_comments, Meta, []) || {Meta, _} <- Rest]),
      add_post_comments(Post, tqpp:vcat([layout_expr(First) | Branches]));
    truqu ->
      Tail = tqpp:hsep([OpD, layout_expr(Right)]),
      tqpp:grouping(tqpp:t(" "), [{0, layout_expr(Left)}, {indent_size(), Tail}])
  end;
layout_binary_op(Op, Left, Right) ->
  OpD = tqpp:t(atom_to_list(Op)),
  LeftD = layout_expr(Left),
  Tail =
    case style() of
      kazoo -> operand_tail(OpD, #{}, Right);
      truqu -> tqpp:hsep([OpD, layout_expr(Right)])
    end,
  tqpp:grouping(tqpp:t(" "), [{0, LeftD}, {indent_size(), Tail}]).

%% Kazoo style: "a orelse b orelse c" (right-nested) is one chain, every operator at the same
%% indent. A parenthesised operand is not part of the chain.
bool_chain(Op, Acc, {op, Meta, Op, Left, Right} = Node) ->
  case erlfmt_scan:get_anno(parens, Meta, false) of
    true -> lists:reverse([{#{}, Node} | Acc]);
    false -> bool_chain(Op, [{Meta, Left} | Acc], Right)
  end;
bool_chain(_, Acc, Right) -> lists:reverse([{#{}, Right} | Acc]).

%% Kazoo style: "Op Operand". Comments on lines of their own above the operand, or above the
%% chain node it starts (OpMeta), go above the operator, not after it; a comment of OpMeta on
%% the operand's own line follows the operand.
operand_tail(OpD, OpMeta, Operand) ->
  {Pre, Doc} = split_pre_comments(Operand),
  {Same, Above} = split_same_line_pre(OpMeta),
  Line = tqpp:hsep([OpD, add_post_comments(Same, Doc)]),
  case Above ++ Pre of
    [] -> Line;
    Comments -> tqpp:vcat(stack_comments(Comments), Line)
  end.

%% E laid out without the comments on lines of their own above it, and those comments; a
%% comment on E's own first line stays with E, trailing.
split_pre_comments(E) when is_tuple(E), tuple_size(E) >= 2, is_map(element(2, E)) ->
  Meta = move_same_line_pre_to_post(element(2, E)),
  {erlfmt_scan:get_anno(pre_comments, Meta, []), layout_expr(setelement(2, E, maps:put(pre_comments, [], Meta)))};
split_pre_comments(E) -> {[], layout_expr(E)}.

split_same_line_pre(Meta) when map_size(Meta) =:= 0 -> {[], []};
split_same_line_pre(Meta) ->
  Moved = move_same_line_pre_to_post(Meta),
  Same = erlfmt_scan:get_anno(post_comments, Moved, []) -- erlfmt_scan:get_anno(post_comments, Meta, []),
  {Same, erlfmt_scan:get_anno(pre_comments, Moved, [])}.

layout_op_top(Op, Left, Right) -> layout_field(Op, Left, Right).

layout_union(Acc, {op, Meta, '|', Left, Right}) ->
  Meta1 =
    case style() of
      kazoo -> move_same_line_pre_to_post(Meta);
      truqu -> Meta
    end,
  layout_union([add_comments(false, Meta1, layout_container_item(Left)) | Acc], Right);
layout_union(Acc, Right) ->
  [X | Xs] = lists:reverse([layout_expr(Right) | Acc]),
  Xs1 = lists:map(tqpp:cat(tqpp:t("| "), _), Xs),
  tqpp:grouping(tqpp:t(" "), [{0, X} | [{-2, X0} || X0 <- Xs1]]).

layout_bin_element(Expr, Size, Types) ->
  tqpp:cat([layout_expr(Expr), layout_bin_size(Size), layout_bin_types(Types)]).

layout_bin_size(default) -> tqpp:empty();
layout_bin_size(Size) -> tqpp:cat(tqpp:t(":"), layout_expr(Size)).

layout_bin_types(default) -> tqpp:empty();
layout_bin_types(Types) ->
  TypesD = lists:map(fun layout_expr/1, Types),
  Joined = tqpp:concat_with(fun (L, R) -> tqpp:cat([L, tqpp:t("-"), R]) end, TypesD),
  tqpp:cat(tqpp:t("/"), Joined).

%%==============================================================================================
%% Dealing with clauses
%%==============================================================================================

-spec layout_clauses(erlfmt_parse:abstract_form() | [erlfmt_parse:abstract_form(), ...]) -> tqpp:document().
layout_clauses({clauses, Meta, Clauses}) ->
  add_comments(false, Meta, clause_list(Clauses, tqpp:empty()));
layout_clauses(Clauses) -> clause_list(Clauses, tqpp:empty()).

%% Clauses separated by ';'. In Kazoo style the last clause is followed by nothing on its
%% line (the enclosing 'end' is on its own line), so a trailing comment is safe there.
clause_list(Clauses, LastSep) ->
  case style() of
    kazoo -> terminated_vcat([clause_parts(C) || C <- Clauses], tqpp:t(";"), LastSep);
    truqu -> layout_vertical_with_sep(Clauses, tqpp:t(";"))
  end.

layout_fun_clauses(Clauses) ->
  terminated_vcat([fun_clause_parts(C) || C <- Clauses], tqpp:t(";"), tqpp:t(".")).

layout_fun_clause({clause, Meta, Head, Guards, Body}) ->
  Doc = do_layout_fun_clause(Head, Guards, Body),
  add_comments(false, Meta, Doc);
layout_fun_clause(Other) ->
  layout_expr(Other).

%% Kazoo: a clause is {Doc, Trail}; Trail is a same-line comment of the body's last
%% expression that must be placed after the separator/terminator. Clauses with
%% post-comments fall back to the generic layout, which keeps them in place.
fun_clause_parts({clause, Meta, Head, Guards, Body} = C) ->
  case {style(), erlfmt_scan:get_anno(post_comments, Meta, [])} of
    {kazoo, []} ->
      {Meta1, ClauseTrail} = split_clause_trail(Meta),
      {Doc, BodyTrail} = do_layout_fun_clause_parts(Head, Guards, Body),
      {add_comments(false, Meta1, Doc), combine_trail(BodyTrail, ClauseTrail)};
    _ -> {layout_fun_clause(C), none}
  end;
fun_clause_parts(C) -> {layout_fun_clause(C), none}.

clause_parts({clause, Meta, Head, Guards, Body} = C) ->
  case {style(), erlfmt_scan:get_anno(post_comments, Meta, [])} of
    {kazoo, []} ->
      {Meta1, ClauseTrail} = split_clause_trail(Meta),
      {Doc, BodyTrail} = layout_clause_parts(Head, Guards, Body),
      {add_comments(false, Meta1, Doc), combine_trail(BodyTrail, ClauseTrail)};
    _ -> {layout_expr(C), none}
  end;
clause_parts(C) -> {layout_expr(C), none}.

%% erlfmt attaches a comment that follows a clause's ';' (or the clause's last token) as a
%% pre-comment of the clause, positioned after the clause's end. Take those out so they
%% can be placed after the separator.
split_clause_trail(Meta) ->
  Pre = erlfmt_scan:get_anno(pre_comments, Meta, []),
  {EndL, EndC} = erlfmt_scan:get_anno(end_location, Meta, {0, 0}),
  {Same, Keep} =
    lists:partition(fun ({comment, #{location := {L, Col}}, _}) -> L =:= EndL andalso Col >= EndC;
                        (_) -> false
                    end,
                    Pre),
  case Same of
    [] -> {Meta, none};
    _ ->
      Trail = tqpp:vcat(lists:map(fun (C) -> layout_comment(inline_comment(C)) end, Same)),
      {maps:put(pre_comments, Keep, Meta), Trail}
  end.

combine_trail(none, T) -> T;
combine_trail(T, none) -> T;
combine_trail(T1, T2) -> tqpp:hsep([T1, T2]).

%% True when the clause list ends with a clause whose trailing comment goes after its
%% last token, so an 'end' that follows must go on its own line.
last_clause_has_trail({clauses, _, Clauses}) -> last_clause_has_trail(Clauses);
last_clause_has_trail(Clauses) when is_list(Clauses), Clauses =/= [] ->
  case style() of
    kazoo ->
      case clause_parts(lists:last(Clauses)) of
        {_, none} -> false;
        _ -> true
      end;
    truqu -> false
  end;
last_clause_has_trail(_) -> false.

do_layout_fun_clause(Head, Guards, Body) ->
  plain_part(do_layout_fun_clause_parts(Head, Guards, Body)).

do_layout_fun_clause_parts(Head, empty, Body) ->
  HeadD = layout_expr(Head),
  {BodyD, Trail} = body_parts(Body),
  Prelude = tqpp:hsep([HeadD, tqpp:t("->")]),
  {tqpp:vcat(Prelude, tqpp:indent(4, BodyD)), Trail};
do_layout_fun_clause_parts(Head, Guards, Body) ->
  HeadD = layout_expr(Head),
  GuardD = tqpp:hsep([tqpp:t("when"), layout_expr(Guards), tqpp:t("->")]),
  {BodyD, Trail} = body_parts(Body),
  GHead = tqpp:grouping(tqpp:t(" "), [{0, HeadD}, {2, GuardD}]),
  {tqpp:vcat(GHead, tqpp:indent(4, BodyD)), Trail}.

layout_clause(Head, Guards, Body) ->
  plain_part(layout_clause_parts(Head, Guards, Body)).

layout_clause_parts(empty, Guards, Body) -> layout_clause_parts(Guards, empty, Body);
layout_clause_parts(Head, empty, Body) ->
  HeadD = layout_expr(Head),
  {BodyD, Trail} = body_parts(Body),
  Prelude = tqpp:hsep([HeadD, tqpp:t("->")]),
  {tqpp:grouping(tqpp:t(" "), [{0, Prelude}, {indent_size(), BodyD}]), Trail};
layout_clause_parts(Head, Guards, Body) ->
  {BodyD, Trail} = body_parts(Body),
  GHead =
    case style() of
      kazoo ->
        HeadD = layout_expr(Head),
        GuardD = tqpp:hsep([tqpp:t("when"), layout_expr(Guards), tqpp:t("->")]),
        tqpp:grouping(tqpp:t(" "), [{0, HeadD}, {2, GuardD}]);
      truqu ->
        HeadD = tqpp:hsep([layout_expr(Head), tqpp:t("when")]),
        GuardD = tqpp:hsep([layout_expr(Guards), tqpp:t("->")]),
        tqpp:grouping(tqpp:t(" "), [{0, HeadD}, {4, GuardD}])
    end,
  {tqpp:grouping(tqpp:t(" "), [{0, GHead}, {indent_size(), BodyD}]), Trail}.

plain_part({Doc, none}) -> Doc;
plain_part({Doc, Trail}) -> tqpp:hsep([Doc, Trail]).

%% Join {Doc, Trail} parts: each gets Sep (or LastSep for the last one) right after Doc,
%% and its trailing comment after that.
terminated_vcat(Parts, Sep, LastSep) ->
  N = length(Parts),
  Items =
    [ case Trail of
        none -> tqpp:cat(Doc, Term);
        _ -> tqpp:hsep([tqpp:cat(Doc, Term), Trail])
      end
    || {I, {Doc, Trail}} <- lists:zip(lists:seq(1, N), Parts),
       Term <- [case I =:= N of true -> LastSep; false -> Sep end]
    ],
  tqpp:vcat(Items).

%% Kazoo: a body that is followed by ';' or '.' on the same line. The last expression's
%% trailing comment is returned separately instead of moved above the expression.
body_parts(Body) when is_list(Body) ->
  case style() of
    kazoo -> layout_block_parts(Body);
    truqu -> {layout_block(Body), none}
  end;
body_parts(Body) -> {layout_block(Body), none}.

layout_block_parts([]) -> {tqpp:empty(), none};
layout_block_parts(Exprs) ->
  {Init, [Last]} = lists:split(length(Exprs) - 1, Exprs),
  InitDocs = [join_trail(Doc, Trail, false, tqpp:t(",")) || E <- Init, {Doc, Trail} <- [block_item(E, false)]],
  {LastDoc, LastTrail} = last_block_part(Last),
  {tqpp:vcat(InitDocs ++ [LastDoc]), LastTrail}.

last_block_part({comment, _, _} = C) -> {layout_comment(own_comment(C)), none};
last_block_part(E) ->
  case block_item(E, false) of
    {Doc, []} -> {Doc, none};
    {Doc, [Trail]} -> {Doc, Trail}
  end.

layout_spec(_, AttrN, FName, [Clause]) ->
  tqpp:cat(layout_spec_clause(tqpp:cat(AttrN, layout_expr(FName)), Clause), tqpp:t("."));
layout_spec(AttrL, AttrN, {atom, Meta, _} = FName, [Clause | Clauses]) ->
  Prelude = tqpp:cat(AttrN, layout_expr(FName)),
  First = layout_spec_clause(Prelude, Clause),
  Spacing = tqpp:indent(AttrL + string:length(erlfmt_scan:get_anno(text, Meta)), tqpp:empty()),
  Rest = lists:map(layout_spec_clause(Spacing, _), Clauses),
  tqpp:cat(vertical_with_sep([First | Rest], tqpp:t(";")), tqpp:t(".")).

layout_spec_clause(Prelude, {spec_clause, _, Head, Body, empty}) ->
  FHeadD = tqpp:cat(layout_expr(Head), tqpp:t(" ->")),
  HeadD = tqpp:cat(Prelude, FHeadD),
  BodyD = layout_expr(Body),
  Broken =
    case style() of
      kazoo -> tqpp:vcat(HeadD, tqpp:indent(10, BodyD));
      truqu -> tqpp:cat(Prelude, tqpp:vcat(FHeadD, tqpp:indent(2, BodyD)))
    end,
  tqpp:alt(tqpp:hsep([HeadD, BodyD]), Broken);
layout_spec_clause(Prelude, {spec_clause, _, Head, Body, Guards}) ->
  HeadD = tqpp:cat([Prelude, layout_expr(Head), tqpp:t(" ->")]),
  BodyD = layout_expr(Body),
  GuardD = layout_expr(Guards),
  tqpp:flat_alt( tqpp:hsep([HeadD, BodyD, tqpp:t("when"), GuardD])
               , tqpp:alt( tqpp:vcat( tqpp:hsep([HeadD, BodyD, tqpp:t("when")])
                                    , tqpp:indent(4, GuardD)
                                    )
                         , tqpp:vcat( tqpp:hsep([HeadD, BodyD])
                                    , tqpp:indent(10, tqpp:hsep([tqpp:t("when"), GuardD]))
                                    )
                         )
               ).

layout_block({body, Meta, Exprs}) ->
  add_comments(false, Meta, layout_block_items(Exprs, tqpp:t(",")));
layout_block(Exprs) -> layout_block_items(Exprs, tqpp:t(",")).

%% Kazoo style: inside a body, own-line comments use %% and end-of-line
%% comments stay on the line of their expression, after the separator.
layout_block_items(Exprs, Sep) ->
  case {style(), Exprs} of
    {truqu, _} -> layout_vertical_with_sep(Exprs, Sep);
    {kazoo, []} -> tqpp:empty();
    {kazoo, _} ->
      Last = [false || _ <- lists:droplast(Exprs)] ++ [true],
      Items = lists:zipwith(fun block_item/2, Exprs, Last),
      tqpp:vcat(lists:zipwith(fun ({Doc, Trail}, IsLast) -> join_trail(Doc, Trail, IsLast, Sep) end, Items, Last))
  end.

block_item({comment, _, _} = C, _IsLast) -> {layout_comment(own_comment(C)), []};
%% The last item is followed by ';' or '.' from the enclosing form, so a trailing
%% comment there would swallow the punctuation. Move it above the expression instead.
block_item(E, true) ->
  Meta = element(2, E),
  All = erlfmt_scan:get_anno(pre_comments, Meta, []) ++ erlfmt_scan:get_anno(post_comments, Meta, []),
  Meta1 = maps:put(post_comments, [], maps:put(pre_comments, lists:map(fun own_comment/1, All), Meta)),
  {layout_expr(setelement(2, E, Meta1)), []};
block_item(E, false) ->
  Meta = element(2, E),
  Start = erlfmt_scan:get_inner_line(Meta),
  Pre = erlfmt_scan:get_anno(pre_comments, Meta, []),
  Post = erlfmt_scan:get_anno(post_comments, Meta, []),
  {Trailing, Own} = lists:partition(fun ({_, #{end_location := {CLine, _}}, _}) -> CLine =:= Start end, Pre),
  Meta1 = maps:put(post_comments, [], maps:put(pre_comments, lists:map(fun own_comment/1, Own), Meta)),
  Doc = layout_expr(setelement(2, E, Meta1)),
  case Trailing ++ Post of
    [] -> {Doc, []};
    Trail -> {Doc, [tqpp:vcat(lists:map(fun (C) -> layout_comment(inline_comment(C)) end, Trail))]}
  end.

join_trail(Doc, [], true, _Sep) -> Doc;
join_trail(Doc, [], false, Sep) -> tqpp:cat(Doc, Sep);
join_trail(Doc, [Trail], false, Sep) -> tqpp:hsep([tqpp:cat(Doc, Sep), Trail]).

inline_comment({comment, Meta, Lines}) -> {comment, Meta, lists:map(fun single_percent/1, Lines)}.

single_percent([$%, $% | Rest]) -> single_percent([$% | Rest]);
single_percent(Line) -> Line.

own_comment({comment, Meta, Lines}) -> {comment, Meta, lists:map(fun double_percent/1, Lines)}.

double_percent([$%, $% | _] = Line) -> Line;
double_percent([$% | _] = Line) -> [$% | Line];
double_percent(Line) -> Line.

vertical_with_sep(Docs, Sep) ->
  tqpp:concat_with(fun (X, Y) -> tqpp:vcat([tqpp:cat(X, Sep), Y]) end, Docs).

layout_vertical_with_sep(Exprs, Sep) ->
  vertical_with_sep([layout_expr(Expr) || Expr <- Exprs], Sep).

layout_guard(Sep, Guards) -> layout_vertical_with_sep(Guards, Sep).

%%==============================================================================================
%% Utils
%%==============================================================================================

maybe_wrap_in_parens(Meta, Doc) ->
  case erlfmt_scan:get_anno(parens, Meta, false) of
    true -> tqpp:cat([tqpp:t("("), Doc, tqpp:t(")")]);
    false -> Doc
  end.

%%==============================================================================================
%% Deal with comments
%%==============================================================================================

add_comments(false, Meta, Doc) ->
  Pre = erlfmt_scan:get_anno(pre_comments, Meta, []),
  Post = erlfmt_scan:get_anno(post_comments, Meta, []),
  case style() of
    kazoo ->
      EndLine = erlfmt_scan:get_inner_end_line(Meta),
      {SamePost, BelowPost} = lists:partition(fun ({_, #{location := {CL, _}}, _}) -> CL =< EndLine end, Post),
      Doc1 = add_pre_comments(Pre, false, Doc),
      Doc2 = add_post_comments(SamePost, Doc1),
      add_below_comments(BelowPost, Doc2);
    truqu ->
      add_post_comments(Post, add_pre_comments(Pre, false, Doc))
  end;
add_comments(AddSpace, Meta, Doc) ->
  Pre = erlfmt_scan:get_anno(pre_comments, Meta, []),
  Start = erlfmt_scan:get_line(Meta),
  RStart = erlfmt_scan:get_inner_line(Meta),
  Separated = AddSpace andalso (RStart - Start) - length(Pre) > 1,
  Post = erlfmt_scan:get_anno(post_comments, Meta, []),
  add_post_comments(Post, add_pre_comments(Pre, Separated, Doc)).

add_below_comments([], Doc) -> Doc;
add_below_comments(Comments, Doc) -> tqpp:vcat(Doc, stack_comments(Comments)).

add_pre_comments([], _, Doc) -> Doc;
add_pre_comments(Comments, true, Doc) ->
  tqpp:vcat([stack_comments(Comments), tqpp:empty(), Doc]);
add_pre_comments(Comments, false, Doc) -> tqpp:vcat(stack_comments(Comments), Doc).

add_post_comments([], Doc) -> Doc;
add_post_comments(Comments, Doc) ->
  case style() of
    %% A trail: whatever follows Doc (a separator, the enclosing ';' or '.') is placed
    %% before the comment, so it is never commented out.
    kazoo -> tqpp:trail(Doc, [stack_comments(lists:map(fun inline_comment/1, Comments))]);
    truqu -> tqpp:hsep([Doc, stack_comments(Comments)])
  end.

stack_comments(Comments) -> tqpp:vcat(lists:map(fun layout_comment/1, Comments)).

layout_comment({comment, _Meta, Lines}) ->
  Fun =
    case style() of
      kazoo -> fun tqpp:comment/1;
      truqu -> fun tqpp:t/1
    end,
  tqpp:vcat(lists:map(Fun, Lines)).

%% Kazoo style: erlfmt_recomment attaches an inline trailing comment on the first
%% element of a container (or the head of a cons) as a pre_comment on an enclosing
%% form/container/cons. Push such same-line comments down to the element's post_comments
%% so they stay on the field/element they document.
fix_inline_pre_comments(Node) when is_tuple(Node), tuple_size(Node) >= 2, is_map(element(2, Node)) ->
  Node0 = map_children(fun fix_inline_pre_comments/1, Node),
  Node1 = fix_qualifier_comments(Node0),
  Meta = element(2, Node1),
  case erlfmt_scan:get_anno(pre_comments, Meta, []) of
    [] -> Node1;
    Pre ->
      {Line, Col} = erlfmt_scan:get_anno(inner_location, Meta, erlfmt_scan:get_anno(location, Meta)),
      %% Only comments that sit inside the node (before its end) belong to its children.
      %% A comment after the node's end (e.g. `{ok, 1}. % note`) must stay where it is.
      End = erlfmt_scan:get_anno(end_location, Meta, {0, 0}),
      {SameLine, KeepPre} =
        lists:partition(
          fun ({_, #{location := {CL, CCol}}, _}) -> CL =:= Line andalso CCol > Col andalso {CL, CCol} < End;
              (_) -> false
          end,
          Pre
        ),
      case SameLine of
        [] -> Node1;
        _ ->
          {Remaining, Node2} = push_comments_down(SameLine, Node1),
          Meta1 = maps:put(pre_comments, KeepPre ++ Remaining, element(2, Node2)),
          setelement(2, Node2, Meta1)
      end
  end;
fix_inline_pre_comments(List) when is_list(List) ->
  lists:map(fun fix_inline_pre_comments/1, List);
fix_inline_pre_comments(Other) -> Other.

%% Kazoo style: a comment written after a comprehension qualifier's comma (on the same
%% line as the previous qualifier's end) is erlfmt-attached to the next qualifier as a
%% pre-comment. Move it to the previous qualifier so it stays trailing on that line.
fix_qualifier_comments({Tag, Meta, Exprs, [First | Rest]}) when
    (Tag =:= lc orelse Tag =:= bc orelse Tag =:= mc), is_map(element(2, First)) ->
  %% A comment after the first qualifier's comma can be attached to the comprehension node.
  {EndL, EndC} = end_of(First),
  Pre = erlfmt_scan:get_anno(pre_comments, Meta, []),
  {Same, Keep} =
    lists:partition(fun ({comment, #{location := {L, Col}}, _}) -> L =:= EndL andalso Col >= EndC;
                        (_) -> false
                    end,
                    Pre),
  First1 = prepend_pre_comments(Same, First),
  Meta1 = maps:put(pre_comments, Keep, Meta),
  {Tag, Meta1, Exprs, move_qualifier_comments([First1 | Rest])};
fix_qualifier_comments({Tag, Meta, Exprs, Quals}) when
    (Tag =:= lc orelse Tag =:= bc orelse Tag =:= mc), is_list(Quals) ->
  {Tag, Meta, Exprs, move_qualifier_comments(Quals)};
%% A comment after the last clause of an 'if' is attached to the 'if' node. Move it onto
%% the last clause so it stays after that clause's body.
fix_qualifier_comments({'if', Meta, [_ | _] = Clauses}) ->
  {Keep, Clauses1} =
    lists:foldl(
      fun (Clause, {Pre, Acc}) ->
          {EndL, EndC} = end_of(Clause),
          {Same, Rest} =
            lists:partition(fun ({comment, #{location := {L, Col}}, _}) -> L =:= EndL andalso Col >= EndC;
                                (_) -> false
                            end,
                            Pre),
          {Rest, [prepend_pre_comments(Same, Clause) | Acc]}
      end,
      {erlfmt_scan:get_anno(pre_comments, Meta, []), []},
      Clauses),
  {'if', maps:put(pre_comments, Keep, Meta), lists:reverse(Clauses1)};
fix_qualifier_comments(Node) -> Node.

%% Walk the qualifiers: each one's same-line-after-its-end comments and the comments
%% on the previous qualifier's end line become post_comments of that qualifier.
move_qualifier_comments([Last]) -> [take_same_line_post(Last, end_of(Last))];
move_qualifier_comments([P, C | Rest]) ->
  P1 = take_same_line_post(P, end_of(P)),
  {P2, C1} = take_same_line_post_from(P1, end_of(P1), C),
  [P2 | move_qualifier_comments([C1 | Rest])];
move_qualifier_comments([]) -> [].

prepend_pre_comments([], Node) -> Node;
prepend_pre_comments(Comments, Node) ->
  Meta = element(2, Node),
  Pre = erlfmt_scan:get_anno(pre_comments, Meta, []),
  setelement(2, Node, maps:put(pre_comments, Comments ++ Pre, Meta)).

end_of(Node) when is_tuple(Node), tuple_size(Node) >= 2, is_map(element(2, Node)) ->
  erlfmt_scan:get_anno(end_location, element(2, Node), {0, 0});
end_of(_) -> {0, 0}.

%% Move Node's own pre-comments that sit on its end line (after the end) to post_comments.
take_same_line_post(Node, {EndL, EndC}) when is_tuple(Node), tuple_size(Node) >= 2, is_map(element(2, Node)) ->
  Meta = element(2, Node),
  Pre = erlfmt_scan:get_anno(pre_comments, Meta, []),
  {Same, Keep} =
    lists:partition(fun ({comment, #{location := {L, Col}}, _}) -> L =:= EndL andalso Col >= EndC;
                        (_) -> false
                    end,
                    Pre),
  case Same of
    [] -> Node;
    _ ->
      Post = erlfmt_scan:get_anno(post_comments, Meta, []),
      setelement(2, Node, maps:put(pre_comments, Keep, maps:put(post_comments, Post ++ Same, Meta)))
  end;
take_same_line_post(Node, _) -> Node.

%% Move comments from Src's pre-comments that sit on the line/column of End (or after)
%% into Dst's post_comments. Returns {UpdatedDst, UpdatedSrc}.
take_same_line_post_from(Dst, End, Src) when is_tuple(Dst), tuple_size(Dst) >= 2, is_map(element(2, Dst)),
                                             is_tuple(Src), tuple_size(Src) >= 2, is_map(element(2, Src)) ->
  {EndL, EndC} = End,
  SMeta = element(2, Src),
  Pre = erlfmt_scan:get_anno(pre_comments, SMeta, []),
  {Same, Keep} =
    lists:partition(fun ({comment, #{location := {L, Col}}, _}) -> L =:= EndL andalso Col >= EndC;
                        (_) -> false
                    end,
                    Pre),
  case Same of
    [] -> {Dst, Src};
    _ ->
      DMeta = element(2, Dst),
      DPost = erlfmt_scan:get_anno(post_comments, DMeta, []),
      Dst1 = setelement(2, Dst, maps:put(post_comments, DPost ++ Same, DMeta)),
      Src1 = setelement(2, Src, maps:put(pre_comments, Keep, SMeta)),
      {Dst1, Src1}
  end;
take_same_line_post_from(Dst, _End, Src) -> {Dst, Src}.

map_children(Fun, Tuple) ->
  [Tag, Meta | Rest] = tuple_to_list(Tuple),
  list_to_tuple([Tag, Meta | lists:map(Fun, Rest)]).

push_comments_down(Comments, Node) ->
  lists:foldl(
    fun (C, {Rem, N}) ->
        case push_one_comment(C, N) of
          {ok, N1} -> {Rem, N1};
          not_found -> {Rem ++ [C], N}
        end
    end,
    {[], Node},
    Comments
  ).

push_one_comment(C, {cons, Meta, Head, Tail}) ->
  case attach_if_same_line(C, Head) of
    {ok, Head1} -> {ok, {cons, Meta, Head1, Tail}};
    not_found ->
      case push_one_comment(C, Head) of
        {ok, Head1} -> {ok, {cons, Meta, Head1, Tail}};
        not_found -> not_found
      end
  end;
push_one_comment(C, {Tag, Meta, [First | Rest]}) when Tag =:= list; Tag =:= tuple; Tag =:= map ->
  case push_to_first_elem(C, First) of
    {ok, First1} -> {ok, {Tag, Meta, [First1 | Rest]}};
    not_found -> not_found
  end;
push_one_comment(C, {Tag, Meta, A, [First | Rest]}) when Tag =:= map; Tag =:= record ->
  case push_to_first_elem(C, First) of
    {ok, First1} -> {ok, {Tag, Meta, A, [First1 | Rest]}};
    not_found -> not_found
  end;
push_one_comment(C, {record, Meta, Expr, Name, [First | Rest]}) ->
  case push_to_first_elem(C, First) of
    {ok, First1} -> {ok, {record, Meta, Expr, Name, [First1 | Rest]}};
    not_found -> not_found
  end;
push_one_comment(C, Node) when is_tuple(Node), tuple_size(Node) >= 2, is_map(element(2, Node)) ->
  [Tag, Meta | Rest] = tuple_to_list(Node),
  case push_one_in_list(C, Rest) of
    {ok, Rest1} -> {ok, list_to_tuple([Tag, Meta | Rest1])};
    not_found -> not_found
  end;
push_one_comment(C, List) when is_list(List) -> push_one_in_list(C, List);
push_one_comment(_, _) -> not_found.

push_one_in_list(_, []) -> not_found;
push_one_in_list(C, [H | T]) ->
  case push_one_comment(C, H) of
    {ok, H1} -> {ok, [H1 | T]};
    not_found ->
      case push_one_in_list(C, T) of
        {ok, T1} -> {ok, [H | T1]};
        not_found -> not_found
      end
  end.

push_to_first_elem(C, First) ->
  case push_one_comment(C, First) of
    {ok, First1} -> {ok, First1};
    not_found -> attach_if_same_line(C, First)
  end.

attach_if_same_line({_, #{location := {CL, CCol}}, _} = C, Node) when
    is_tuple(Node), tuple_size(Node) >= 2, is_map(element(2, Node)) ->
  Meta = element(2, Node),
  case erlfmt_scan:get_anno(end_location, Meta, undefined) of
    {CL, EndCol} when CCol >= EndCol ->
      Post = erlfmt_scan:get_anno(post_comments, Meta, []),
      {ok, setelement(2, Node, maps:put(post_comments, [C | Post], Meta))};
    _ -> not_found
  end;
attach_if_same_line(_, _) -> not_found.

%% Local variables:
%% mode: erlang
%% erlang-indent-level: 2
%% indent-tabs-mode: nil
%% fill-column: 96
%% coding: utf-8
%% End:

%%==============================================================================================
%% Kazoo style: comment placement
%%==============================================================================================

%% erlfmt attaches an end-of-line comment as a pre_comment of the outermost node that starts
%% on that line, so in "{a, %% c" the comment lands on the whole form or container rather
%% than on "a", and the comment in "foo(); % c" lands on the next clause. Kazoo style keeps
%% a comment at the end of the code it followed, so before fix_inline_pre_comments/1 every
%% node is visited:
%%
%% - a pre_comment on the node's own first line is pushed down to the last item that ends
%%   before it on that line, inside the innermost collection whose span continues past the
%%   comment (that collection is then laid out vertically, as an item carries a comment).
%%   In a clause, a comment after "->" goes above the first body expression. Without such
%%   a place it becomes a post_comment of the node when the node ends before it on that
%%   line, and stays a pre_comment otherwise;
%%   A comment right after an opener whose first item starts on a later line, as in
%%   "[%% c", goes above that first item. Otherwise, in any node, it becomes a post_comment
%%   of the last child that ends before it on that line, so "case X of % c" keeps it on X;
%% - a pre_comment of a node that lies on the last line of the preceding sibling, after it,
%%   becomes a post_comment of that sibling;
%% - erlfmt attaches a comment behind a closer, as in "end. % c" or "]), % c", to the last
%%   node inside, which ends on an earlier line; it goes to the innermost node that ends on
%%   the comment's line, before it.
%%
%% Post comments are rendered trailing (tqpp:trail/2), behind any separator.
sink_tree(Node) when is_tuple(Node), tuple_size(Node) >= 2 ->
  Node1 = sink_same_line_pre(Node),
  Node2 = lists:foldl( fun (I, N) -> setelement(I, N, sink_child(element(I, N))) end
                     , Node1
                     , lists:seq(3, tuple_size(Node1))
                     ),
  hoist_trailing(Node2);
sink_tree(Node) -> Node.

%% Comments behind Node's closer, held by a node inside that ends on an earlier line.
hoist_trailing(Node) ->
  case is_node(Node) andalso span(Node) of
    {_, {EndLine, _} = Stop} ->
      Behind = fun (C) -> comment_line(C) =:= EndLine andalso comment_location(C) > Stop end,
      {Node1, Taken} = take_children_post(Node, Behind, EndLine),
      lists:foldl(fun add_post_comment/2, Node1, Taken);
    _ -> Node
  end.

take_children_post(Node, Pred, Line) ->
  lists:foldl( fun (I, {N, Acc}) ->
                   {E, Taken} = take_post(element(I, N), Pred, Line),
                   {setelement(I, N, E), Acc ++ Taken}
               end
             , {Node, []}
             , lists:seq(3, tuple_size(Node))
             ).

take_post(List, Pred, Line) when is_list(List) ->
  lists:foldl( fun (E, {Es, Acc}) ->
                   {E1, Taken} = take_post(E, Pred, Line),
                   {Es ++ [E1], Acc ++ Taken}
               end
             , {[], []}
             , List
             );
take_post(Node, Pred, Line) ->
  case is_node(Node) andalso element(1, Node) =/= comment of
    false -> {Node, []};
    true ->
      {Node1, Deeper} = take_children_post(Node, Pred, Line),
      Meta = element(2, Node1),
      EndsEarlier =
        case code_stop(Node1) of
          {L, _} -> L < Line;
          _ -> false
        end,
      case EndsEarlier andalso lists:partition(Pred, erlfmt_scan:get_anno(post_comments, Meta, [])) of
        {[_ | _] = Taken, []} ->
          %% the span no longer reaches the comment: a one-line list stays one line
          Meta1 = maps:put(end_location, code_stop(Node1), Meta),
          {setelement(2, Node1, maps:put(post_comments, [], Meta1)), Deeper ++ Taken};
        {[_ | _] = Taken, Keep} -> {setelement(2, Node1, maps:put(post_comments, Keep, Meta)), Deeper ++ Taken};
        _ -> {Node1, Deeper}
      end
  end.

sink_child(Nodes) when is_list(Nodes) ->
  case lists:any(fun is_node/1, Nodes) of
    true -> lists:map(fun sink_tree/1, transfer_to_siblings(forward_on_line(Nodes)));
    false -> Nodes
  end;
sink_child(Node) -> sink_tree(Node).

%% In "a, b % c" erlfmt gives the comment to a, the first item that starts on the line; it
%% goes to b, the last one that ends before it.
forward_on_line(Nodes) ->
  Indexed = enumerate(Nodes),
  Moves = [ {I, J, C}
            || {I, X} <- Indexed,
               is_node(X),
               element(1, X) =/= comment,
               C <- erlfmt_scan:get_anno(pre_comments, element(2, X), []),
               J <- [last_on_line(Indexed, I, comment_location(C))],
               J =/= none,
               J > I
          ],
  lists:foldl(fun move_to_sibling/2, Nodes, Moves).

last_on_line(Indexed, From, Loc) ->
  case [{J, N} || {J, N} <- Indexed, J >= From, is_node(N), ends_before_on_line(N, Loc)] of
    [] -> none;
    Before ->
      {J, Last} = lists:last(Before),
      {_, Stop} = span(Last),
      case [N || {K, N} <- Indexed, K > J, is_node(N), starts_between(N, Stop, Loc)] of
        [] -> J;
        _ -> none
      end
  end.

move_to_sibling({I, J, C}, Nodes) ->
  X = lists:nth(I, Nodes),
  Meta = element(2, X),
  X1 = setelement(2, X, maps:put(pre_comments, erlfmt_scan:get_anno(pre_comments, Meta, []) -- [C], Meta)),
  replace_nth(replace_nth(Nodes, I, X1), J, add_post_comment(C, lists:nth(J, Nodes))).

transfer_to_siblings([A, B | Rest]) ->
  case is_node(A) andalso element(1, A) =/= comment andalso is_node(B) of
    true ->
      {A1, B1} = transfer_trailing(A, B),
      [A1 | transfer_to_siblings([B1 | Rest])];
    false -> [A | transfer_to_siblings([B | Rest])]
  end;
transfer_to_siblings(Nodes) -> Nodes.

transfer_trailing(A, B) ->
  Meta = element(2, B),
  case {erlfmt_scan:get_anno(pre_comments, Meta, []), span(A)} of
    {[], _} -> {A, B};
    {_, {_, none}} -> {A, B};
    {Pre, {_, {EndLine, _} = Stop}} ->
      {Trailing, Rest} =
        lists:partition( fun (C) -> comment_line(C) =:= EndLine andalso comment_location(C) > Stop end
                       , Pre
                       ),
      case Trailing of
        [] -> {A, B};
        _ ->
          {lists:foldl(fun add_post_comment/2, A, Trailing), setelement(2, B, maps:put(pre_comments, Rest, Meta))}
      end
  end.

sink_same_line_pre(Node) ->
  case element(2, Node) of
    Meta when is_map(Meta), is_map_key(location, Meta) ->
      case erlfmt_scan:get_anno(pre_comments, Meta, []) of
        [] -> Node;
        Pre ->
          Line = erlfmt_scan:get_inner_line(Meta),
          {Same, Rest} = lists:partition(fun (C) -> comment_line(C) =:= Line end, Pre),
          Node1 = setelement(2, Node, maps:put(pre_comments, Rest, Meta)),
          lists:foldl(fun sink_or_keep/2, Node1, Same)
      end;
    _ -> Node
  end.

sink_or_keep(Comment, Node) ->
  case sink_comment(Comment, Node) of
    {ok, Node1} -> Node1;
    none ->
      case ends_before_on_line(Node, comment_location(Comment)) of
        true -> add_post_comment(Comment, Node);
        false -> add_pre_comment(Comment, Node)
      end
  end.

sink_comment(Comment, Node) ->
  case child_containing(Node, comment_location(Comment)) of
    {Path, Child} ->
      case sink_comment(Comment, Child) of
        {ok, Child1} -> {ok, set_child(Node, Path, Child1)};
        none -> first_ok(Comment, Node, [fun attach_inside/2, fun attach_after_child/2])
      end;
    none ->
      first_ok(Comment, Node, [fun attach_inside/2, fun attach_to_body/2, fun attach_after_child/2])
  end.

first_ok(_, _, []) -> none;
first_ok(Comment, Node, [F | Fs]) ->
  case F(Comment, Node) of
    none -> first_ok(Comment, Node, Fs);
    Ok -> Ok
  end.

%% Attach the comment to the last item of Node that ends before it on its line. Only inside a
%% collection that spans past the comment (its closer is on a later line), and only if no other
%% child starts between that item and the comment.
attach_inside(Comment, Node) ->
  Loc = comment_location(Comment),
  case contains(Node, Loc) of
    false -> none;
    true ->
      case collection_items(Node) of
        none -> none;
        Items ->
          case [{P, I} || {P, I} <- Items, ends_before_on_line(I, Loc)] of
            [] -> attach_first(Comment, Node, Items);
            Before ->
              {Path, Item} = lists:last(Before),
              {_, Stop} = span(Item),
              case [C || {_Path, C} <- children(Node), starts_between(C, Stop, Loc)] of
                [] -> {ok, set_child(Node, Path, add_post_comment(Comment, Item))};
                _ -> none
              end
          end
      end
  end.

%% A comment behind the opener, before a first item that starts on a later line: above that
%% item ("[%% c" is how a vertical container prints it).
attach_first(_, _, []) -> none;
attach_first(Comment, Node, [{Path, First} | _]) ->
  {Line, _} = comment_location(Comment),
  case span(First) of
    {{FirstLine, _}, _} when FirstLine > Line ->
      Pre = erlfmt_scan:get_anno(pre_comments, element(2, First), []),
      {ok, set_child(Node, Path, setelement(2, First, maps:put(pre_comments, [Comment | Pre], element(2, First))))};
    _ -> none
  end.

%% Any other node: the last child that ends before the comment on its line, if nothing starts
%% between them. Collections are left to attach_inside/2.
attach_after_child(Comment, Node) ->
  Loc = comment_location(Comment),
  case collection_items(Node) =:= none andalso [{P, C} || {P, C} <- children(Node), ends_before_on_line(C, Loc)] of
    [_ | _] = Before ->
      {Path, Child} = lists:last(lists:sort(fun ({_, A}, {_, B}) -> span_stop(A) =< span_stop(B) end, Before)),
      {_, Stop} = span(Child),
      case [C || {_, C} <- children(Node), starts_between(C, Stop, Loc), not keyword_before(C, Loc)] of
        [] -> {ok, set_child(Node, Path, add_post_comment(Comment, Child))};
        _ -> none
      end;
    _ -> none
  end.

span_stop(Node) -> element(2, span(Node)).

%% A node whose span starts at a keyword, like the clauses of "try X of % c", that holds
%% nothing before the comment.
keyword_before(Node, Loc) ->
  contains(Node, Loc) andalso lists:all(fun ({_, C}) -> starts_after(C, Loc) end, children(Node)).

%% Where Node's code ends: erlfmt extends end_location over a node's post_comments.
code_stop(Node) ->
  Meta = element(2, Node),
  case erlfmt_scan:get_anno(post_comments, Meta, []) of
    [] -> span_stop(Node);
    _ ->
      case [S || {_, C} <- children(Node), S <- [code_stop(C)], S =/= none] of
        [] -> maps:get(location, Meta, none);
        Stops -> lists:max(Stops)
      end
  end.

%% A comment after "->" in a clause whose body starts on a later line: above the body's first
%% expression, indented with the body.
attach_to_body(Comment, {clause, _, Head, Guards, [First | Rest]} = Clause) ->
  Loc = comment_location(Comment),
  HeadParts = [N || N <- [Head, Guards], is_node(N)],
  case lists:all(fun (N) -> ends_before(N, Loc) end, HeadParts) andalso starts_after(First, Loc) of
    true -> {ok, setelement(5, Clause, [add_pre_comment(Comment, First) | Rest])};
    false -> none
  end;
attach_to_body(_, _) -> none.

%% Collections whose items are laid out one per line once any of them carries a comment.
collection_items({list, _, Items}) -> indexed(3, Items);
collection_items({tuple, _, Items}) -> indexed(3, Items);
collection_items({bin, _, Items}) -> indexed(3, Items);
collection_items({map, _, Items}) -> indexed(3, Items);
collection_items({map, _, _, Items}) -> indexed(4, Items);
collection_items({record, _, _, Items}) -> indexed(4, Items);
collection_items({record, _, _, _, Items}) -> indexed(5, Items);
collection_items({call, _, _, Items}) -> indexed(4, Items);
collection_items({macro_call, _, _, Items}) when is_list(Items) -> indexed(4, Items);
collection_items({args, _, Items}) -> indexed(3, Items);
collection_items({attribute, _, _, Items}) when is_list(Items) -> indexed(4, Items);
collection_items({cons, _, Head, Tail}) -> [{3, Head}, {4, Tail}];
collection_items({op, _, '|', _, _} = Op) ->
  [{{union, N}, B} || {N, B} <- enumerate(union_branches(Op))];
collection_items(_) -> none.

indexed(I, Items) -> [{{I, J}, X} || {J, X} <- enumerate(Items), is_node(X)].

enumerate(List) -> lists:zip(lists:seq(1, length(List)), List).

union_branches({op, _, '|', L, R}) -> [L | union_branches(R)];
union_branches(X) -> [X].

union_rebuild({op, M, '|', _, R}, [B | Bs]) -> {op, M, '|', B, union_rebuild(R, Bs)};
union_rebuild(_, [B]) -> B.

children(Node) ->
  lists:append([child_entries(I, element(I, Node)) || I <- lists:seq(3, tuple_size(Node))]).

child_entries(I, E) when is_list(E) -> [{{I, J}, X} || {J, X} <- enumerate(E), is_node(X)];
child_entries(I, E) ->
  case is_node(E) of
    true -> [{I, E}];
    false -> []
  end.

child_containing(Node, Loc) ->
  case [{P, C} || {P, C} <- children(Node), contains(C, Loc)] of
    [First | _] -> First;
    [] -> none
  end.

set_child(Node, {union, N}, New) -> union_rebuild(Node, replace_nth(union_branches(Node), N, New));
set_child(Node, {I, J}, New) -> setelement(I, Node, replace_nth(element(I, Node), J, New));
set_child(Node, I, New) -> setelement(I, Node, New).

replace_nth(List, N, New) ->
  {Before, [_ | After]} = lists:split(N - 1, List),
  Before ++ [New | After].

is_node(T) -> is_tuple(T) andalso tuple_size(T) >= 2 andalso is_map(element(2, T)).

span(Node) ->
  Meta = element(2, Node),
  Start = maps:get(inner_location, Meta, maps:get(location, Meta, none)),
  Stop = maps:get(inner_end_location, Meta, maps:get(end_location, Meta, none)),
  {Start, Stop}.

contains(Node, Loc) ->
  case span(Node) of
    {none, _} -> false;
    {_, none} -> false;
    {Start, Stop} -> Start < Loc andalso Loc < Stop
  end.

ends_before(Node, Loc) ->
  case span(Node) of
    {_, none} -> false;
    {_, Stop} -> Stop =< Loc
  end.

ends_before_on_line(Node, {Line, _} = Loc) ->
  case span(Node) of
    {_, {Line, _} = Stop} -> Stop =< Loc;
    _ -> false
  end.

starts_after(Node, Loc) ->
  case span(Node) of
    {none, _} -> false;
    {Start, _} -> Start > Loc
  end.

starts_between(Node, Stop, Loc) ->
  case span(Node) of
    {none, _} -> false;
    {Start, _} -> Start > Stop andalso Start < Loc
  end.

comment_location({comment, #{location := Loc}, _}) -> Loc.

comment_line(Comment) -> element(1, comment_location(Comment)).

add_post_comment(Comment, Node) ->
  Meta = element(2, Node),
  Post = erlfmt_scan:get_anno(post_comments, Meta, []),
  setelement(2, Node, maps:put(post_comments, Post ++ [Comment], Meta)).

add_pre_comment(Comment, Node) ->
  Meta = element(2, Node),
  Pre = erlfmt_scan:get_anno(pre_comments, Meta, []),
  setelement(2, Node, maps:put(pre_comments, Pre ++ [Comment], Meta)).
