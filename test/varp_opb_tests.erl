%%% OPB files (varp_opb): the parser on the examples in formulas/opb,
%%% the optimisation loop of bj and bt against a brute force search
%%% over every assignment, and the opb dump plugin read back
-module(varp_opb_tests).
-include_lib("eunit/include/eunit.hrl").
-include("../src/varp.hrl").

opb(Name) ->
    filename:join([varp_tc:top(), "formulas", "opb", Name]).

parse_test() ->
    {pbo, Dummy} = varp_opb:load(opb("dummy.opb")),
    ?assertEqual(5, length(Dummy)),
    ?assertMatch({min, [{1, <<"x2">>}, {-1, <<"x3">>}]}, hd(Dummy)),
    %% a constraint whose terms are spread over three lines
    ?assertEqual({clause, '>=', [{-1, <<"x1">>}, {4, <<"x2">>}, {-2, <<"x5">>}], 3},
		 lists:nth(3, Dummy)),
    ?assertMatch({clause, '>=', [{1234567890123456789, <<"x4">>}, {4, <<"x3">>}], 10},
		 lists:nth(4, Dummy)),
    ?assertMatch({clause, '=', [_, _, _, _], 5}, lists:nth(5, Dummy)),
    %% the non-linear format: a product of literals, ~ the negation
    {pbo, NDummy} = varp_opb:load(opb("ndummy.opb")),
    ?assertMatch({min, [{1, [<<"x2">>, <<"x3">>]}, {-1, <<"x3">>}]}, hd(NDummy)),
    ?assertMatch({clause, '>=', [{1, <<"x1">>}, {4, [<<"x1">>, {'not', <<"x2">>}]}, {-2, <<"x5">>}], 2},
		 lists:nth(2, NDummy)),
    %% +1*x1 with the star, no objective
    ?assertMatch({pbs, [{clause, '>=', [{1, <<"v1">>}, {1, <<"v2">>}, {-1, <<"v3">>}, {-1, <<"v4">>}], 1}, _]},
		 varp_opb:load(opb("unsat.opb"))),
    ?assertMatch({pbo, [{min, _} | _]}, varp_opb:load(opb("garden9x9.opb"))),
    %% errors carry the line
    ?assertMatch({{error, 2, no_integer}, _}, varp_opb:parse(<<"* c\n1 x1 >= ;\n">>)),
    ?assertMatch({{error, 1, missing_semicolon}, _}, varp_opb:parse(<<"1 x1 >= 1\n2 x2 >= 1;">>)),
    ?assertMatch({{error, 1, missing_literal}, _}, varp_opb:parse(<<"1 >= 1;">>)).

%% bj and bt find the optimum the brute force search finds, as rules
%% and as trees
optimum_test_() ->
    [{lists:flatten(io_lib:format("~s ~w ~w", [Name, Do, Opts])),
      fun() ->
	      File = opb(Name ++ ".opb"),
	      {_, Clauses} = varp_opb:load(File),
	      Want = brute(Clauses),
	      ?assertEqual(Want, solve(File, Do, Opts))
      end}
     || Name <- ["dummy", "ndummy", "factor", "unsat"],
	{Do, Opts} <- [{backjump, #{}}, {backtrack, #{}},
		       {backjump, #{rules => false}}, {backjump, #{eq => tree}},
		       {backjump, #{eq => channel}}]].

%% the Steiner triple system of 27 points, whose optimum is 18 (times
%% the file's 10^24, beyond any machine word)
stein27_test() ->
    ?assertEqual(18 * 1000000000000000000000000,
		 solve(opb("stein27_bignum.opb"), backjump, #{})).

%% the command line: o lines, the model count, the verdict
cli_test_() ->
    {timeout, 120,
     fun() ->
	     {Code, Out} = varp_tc:cli(["sat", "bj", opb("factor.opb")]),
	     ?assertEqual(0, Code),
	     ?assertNotEqual(nomatch, string:find(Out, "o 5\n")),
	     ?assertNotEqual(nomatch, string:find(Out, "% OPTIMUM 5\n")),
	     {30, Out2} = varp_tc:cli(["--starexec", "true", "--print", "false", "sat", "bj", opb("factor.opb")]),
	     ?assertEqual("o 7\no 5\ns OPTIMUM FOUND\n", Out2),
	     {0, Out3} = varp_tc:cli(["sat", "bj", opb("unsat.opb")]),
	     ?assertNotEqual(nomatch, string:find(Out3, "% 0\n"))
     end}.

%% the opb plugin: what the solver holds, read back as a file of its own
dump_test_() ->
    [{"an OPB source dumped keeps its optimum",
      fun() ->
	      Out = varp_tc:tmpfile("factor_dump.opb"),
	      {continue, _, _} = run(varp_opb:load(opb("factor.opb")), [{satisfy, []}, {opb, [{file, Out}]}], #{}),
	      {ok, Text} = file:read_file(Out),
	      ?assertNotEqual(nomatch, string:find(Text, "min: ")),
	      ?assertEqual(5, solve(Out, backjump, #{}))
      end},
     {"a varp formula under --ops pb: the dump has the same number of models",
      fun() ->
	      %% a reified equality (its guard undecided), a comparison, trees
	      %% under --eq tree; counted with bt, which has to see the split
	      %% variable determined
	      Text = "declare X:4, Y:4; (Y == 3*X + 2) || X > 10",
	      [begin
		   Out = varp_tc:tmpfile("formula_dump_" ++ atom_to_list(Eq) ++ ".opb"),
		   Opts = #{ ops => pb, eq => Eq },
		   {_, _, _} = varp_tc:run(Text, [{satisfy, []}, {opb, [{file, Out}, {symbols, true}]}], Opts),
		   {ok, Dump} = file:read_file(Out),
		   ?assertMatch({_, _}, binary:match(Dump, <<"* x">>)),
		   ?assertMatch({_, _}, binary:match(Dump, <<" is X[0]\n">>)),
		   ?assertEqual(varp_tc:count(Text, Opts), count(Out))
	       end || Eq <- [rule, tree, channel]]
      end},
     {"--native writes the solver's own clauses and rules, not OPB",
      fun() ->
	      Out = varp_tc:tmpfile("native_dump.txt"),
	      Text = "declare A,B,C,D,E; [EQ 1](A,B,C,D,E) && (A || B)",
	      varp_tc:run(Text, [{satisfy, []}, {opb, [{file, Out}, {native, true}]}], #{ ops => pb }),
	      {ok, Dump} = file:read_file(Out),
	      Lines = string:split(Dump, "\n", all),
	      %% the one rule with its guard, varp's numbers, clauses as comments
	      ?assertMatch([_], [L || L <- Lines, binary:match(L, <<" <-> +1 x1 +1 x2 +1 x3 +1 x4 +1 x5 = 1 ;">>) =/= nomatch]),
	      ?assertMatch([_ | _], [L || L <- Lines, binary:match(L, <<"* {">>) =/= nomatch]),
	      ?assertMatch({_, _}, binary:match(Dump, <<"* native: ">>)),
	      ?assertEqual(nomatch, binary:match(Dump, <<"#variable=">>)),
	      %% with --symbols the literals are named
	      Out2 = varp_tc:tmpfile("native_dump_symbols.txt"),
	      varp_tc:run(Text, [{satisfy, []}, {opb, [{file, Out2}, {native, true}, {symbols, true}]}], #{ ops => pb }),
	      {ok, Dump2} = file:read_file(Out2),
	      ?assertMatch({_, _}, binary:match(Dump2, <<"+1 A +1 B +1 C +1 D +1 E = 1 ;">>))
      end},
     {"an unsatisfiable formula dumps as an unsatisfiable file",
      fun() ->
	      Out = varp_tc:tmpfile("unsat_dump.opb"),
	      Text = "declare X:4, Y:4; Y == 3*X + 2 && Y == 3*X + 1",
	      varp_tc:run(Text, [{satisfy, []}, {opb, [{file, Out}]}], #{ ops => pb }),
	      ?assertEqual(unsat, solve(Out, backjump, #{}))
      end}].

%% the file through varp:do_run: unsat, sat, or the optimum proved
solve(File, Do, Opts) ->
    case run(varp_opb:load(File), [{satisfy, []}, {Do, [{max, 1}]}], Opts) of
	{inconsistent, _, _} -> unsat;
	{done, _, #bs{ objective = {_, _, Best} }} when is_integer(Best) -> Best;
	{_, Ms, #bs{ objective = undefined }} when Ms =/= [] -> sat;
	Other -> {unexpected, Other}
    end.

%% the models of a file without an objective
count(File) ->
    case run(varp_opb:load(File), [{satisfy, []}, {backtrack, [{max, 0}]}], #{}) of
	{inconsistent, _, _} -> 0;
	{_, Ms, _} when is_list(Ms) -> length(Ms)
    end.

run(Formula, Do, Opts) ->
    {ok, _} = application:ensure_all_started(varp),
    GOpts0 = varp:load_option_list([{print, false}, {undeclared, none} | maps:to_list(Opts)]),
    GOpts = GOpts0#{ meta => #{} },
    GDo = varp:parse_do(Do),
    length(Do) =:= length(GDo) orelse erlang:error({unknown_plugin, Do}),
    varp:do_run(GDo, [], Formula, GOpts).

%% ------------------------------------------------------------------
%% brute force: every assignment of the variables
%% ------------------------------------------------------------------
brute(Clauses) ->
    Cs = [C || C = {clause, _, _, _} <- Clauses],
    Obj = [O || O = {Dir, _} <- Clauses, Dir =:= min orelse Dir =:= max],
    Vars = lists:usort(lists:append([vars(Ts) || {clause, _, Ts, _} <- Cs] ++
					[vars(Ts) || {_, Ts} <- Obj])),
    Vals = [sum(Ts, A) || A <- assignments(Vars, #{}),
			  lists:all(fun(C) -> holds(C, A) end, Cs),
			  {_, Ts} <- case Obj of [] -> [{none, []}]; _ -> Obj end],
    case {Obj, Vals} of
	{_, []} -> unsat;
	{[], _} -> sat;
	{[{min, _}], _} -> lists:min(Vals);
	{[{max, _}], _} -> lists:max(Vals)
    end.

vars(Ts) -> lists:append([lit_vars(L) || {_, L} <- Ts]).
lit_vars(X) when is_binary(X) -> [X];
lit_vars({'not', X}) -> lit_vars(X);
lit_vars(Xs) when is_list(Xs) -> lists:append([lit_vars(X) || X <- Xs]).

assignments([], A) -> [A];
assignments([V | Vs], A) ->
    assignments(Vs, A#{ V => false }) ++ assignments(Vs, A#{ V => true }).

lit(X, A) when is_binary(X) -> maps:get(X, A);
lit({'not', X}, A) -> not lit(X, A);
lit(Xs, A) when is_list(Xs) -> lists:all(fun(X) -> lit(X, A) end, Xs).

sum(Ts, A) -> lists:sum([C || {C, L} <- Ts, lit(L, A)]).

holds({clause, Op, Ts, C}, A) ->
    S = sum(Ts, A),
    case Op of
	'>=' -> S >= C; '<=' -> S =< C; '=' -> S =:= C;
	'!=' -> S =/= C; '<' -> S < C; '>' -> S > C
    end.
