%%% --proof-output memory: the DRUP log kept in RAM and replayed
%%% against a clone of the built formula (varp_proof): every learnt
%%% clause RUP-checked, its antecedents recovered, the refutation
%%% marked back to the original clauses it used
-module(varp_proof_tests).
-include_lib("eunit/include/eunit.hrl").
-include("../src/varp.hrl").

summary(Text, Do) ->
    erase(varp_proof_summary),
    R = varp_tc:run(Text, Do, #{proof_output => memory}),
    {R, get(varp_proof_summary)}.

%% (C || D || B) is not needed: the core is the other five gates
tiny_test() ->
    T = "declare A,B,C,D; (A||B) && (A||!B) && (!A||C) && (!A||!C||D) && (!A||!D) && (C || D || B)",
    {{?INCONSISTENT,_,_}, S} = summary(T, [{satisfy,[]},{backjump,[]}]),
    ?assertMatch(#{ refuted := true, failed := [], steps := 2, checked := 2 }, S),
    %% folded at level 0 the formula is its six disjunctions, and
    %% five of them are the core
    #{ core := Core, used := Used, originals := N } = S,
    ?assertEqual(2, length(Used)),
    ?assertEqual(5, length(Core)),
    ?assertEqual(6, N).

%% a longer refutation with level-0 units on the way: every step
%% derivable, the core a part of the formula
pigeon_test_() ->
    {timeout, 60, fun() ->
	T = "( ([A p=1..6] [E h=1..5] P(p,h)) and"
	    "  ([A h=1..5] [A p=1..6] [A q=1..6,p<q] not (P(p,h) and P(q,h))) )",
	{{?INCONSISTENT,_,_}, S} = summary(T, [{satisfy,[]},{backjump,[]}]),
	#{ steps := Steps, checked := Checked, core := Core, originals := N } = S,
	?assertMatch(#{ refuted := true, failed := [] }, S),
	?assertEqual(Steps, Checked),
	?assert(length(Core) > 0 andalso length(Core) =< N)
    end}.

%% a model: the log is counted, nothing is replayed
sat_test() ->
    {{R,_,_}, S} = summary("declare X:4, Y:4; X*Y == 12 && X < Y", [{satisfy,[]},{backjump,[]}]),
    ?assertNotEqual(?INCONSISTENT, R),
    ?assertMatch(#{ refuted := false, replayed := false }, S).

%% the log itself: steps in order, chains and core kept in the table
table_test() ->
    P = varp_proof:open(),
    varp_proof:add(P, a, [1, 2]),
    varp_proof:add(P, d, [1, 2]),
    varp_proof:add(P, a, []),
    ?assertEqual([{1,a,[1,2]}, {2,d,[1,2]}, {3,a,[]}], varp_proof:steps(P)),
    ?assertEqual(undefined, varp_proof:core(P)),
    ?assertEqual([], varp_proof:chains(P)),
    varp_proof:close(P).

%% --lrat: the proof as <base>.cnf and <base>.lrat, accepted by the
%% checker; a tampered hint is not
lrat_test_() ->
    {timeout, 60, fun() ->
	Base = varp_tc:tmpfile("proof_lrat"),
	T = "( ([A p=1..6] [E h=1..5] P(p,h)) and"
	    "  ([A h=1..5] [A p=1..6] [A q=1..6,p<q] not (P(p,h) and P(q,h))) )",
	{?INCONSISTENT,_,_} = varp_tc:run(T, [{satisfy,[]},{backjump,[]}],
					  #{proof_output => memory, lrat => Base}),
	Cnf = Base ++ ".cnf", Lrat = Base ++ ".lrat",
	?assertEqual(ok, varp_lrat:check(Cnf, Lrat)),
	{ok, Bin} = file:read_file(Lrat),
	Lines = string:split(Bin, "\n", all),
	?assert(length(Lines) > 100),
	%% every line is an addition or a deletion with increasing ids
	Ids = [binary_to_integer(hd(string:lexemes(L, " "))) || L <- Lines, L =/= <<>>],
	?assertEqual(Ids, lists:usort(Ids)),
	%% the last addition is the empty clause
	Last = lists:last([L || L <- Lines, L =/= <<>>]),
	?assertMatch([_, <<"0">> | _], string:lexemes(Last, " ")),
	%% drop the first hint of the last step: no longer a proof
	[Id, <<"0">> | Hints] = string:lexemes(Last, " "),
	Broken = [Id, <<" 0 ">>, lists:join(" ", tl(Hints)), <<"\n">>],
	ok = file:write_file(Lrat ++ ".bad",
			     [lists:join("\n", lists:droplast([L || L <- Lines, L =/= <<>>])),
			      "\n", Broken]),
	?assertMatch({error, _}, varp_lrat:check(Cnf, Lrat ++ ".bad"))
    end}.

%% the hints are in propagation order: a strict checker (each hint
%% unit under the earlier ones) accepts a proof with learnt units
%% on the way and the empty clause from a level-0 conflict
lrat_tiny_test() ->
    Base = varp_tc:tmpfile("proof_tiny"),
    T = "declare A,B,C,D; (A||B) && (A||!B) && (!A||C) && (!A||!C||D) && (!A||!D) && (C || D || B)",
    {?INCONSISTENT,_,_} = varp_tc:run(T, [{satisfy,[]},{backjump,[]}],
				      #{proof_output => memory, lrat => Base}),
    ?assertEqual(ok, varp_lrat:check(Base ++ ".cnf", Base ++ ".lrat")),
    {ok, Cnf} = file:read_file(Base ++ ".cnf"),
    %% the formula folded at level 0: the six disjunctions, no gates
    ?assertMatch([<<"p cnf 7 6">> | _], string:split(Cnf, "\n", all)).

%% --veripb: the formula as OPB, the proof as rup steps with hints
%% when every antecedent is a clause, the empty clause last
veripb_test_() ->
    {timeout, 60, fun() ->
	Base = varp_tc:tmpfile("proof_veripb"),
	T = "( ([A p=1..6] [E h=1..5] P(p,h)) and"
	    "  ([A h=1..5] [A p=1..6] [A q=1..6,p<q] not (P(p,h) and P(q,h))) )",
	{?INCONSISTENT,_,_} = varp_tc:run(T, [{satisfy,[]},{backjump,[]}],
					  #{proof_output => memory, veripb => Base}),
	{ok, Opb} = file:read_file(Base ++ ".opb"),
	{ok, Pbp} = file:read_file(Base ++ ".pbp"),
	Constraints = [L || L <- string:split(Opb, "\n", all), L =/= <<>>, binary:first(L) =/= $*],
	N = length(Constraints),
	?assert(N > 0),
	?assert(lists:all(fun(L) -> binary:match(L, <<">= 1 ;">>) =/= nomatch end, Constraints)),
	Lines = [L || L <- string:split(Pbp, "\n", all), L =/= <<>>],
	?assertEqual(<<"pseudo-Boolean proof version 2.0">>, hd(Lines)),
	?assertEqual(list_to_binary(io_lib:format("f ~w", [N])), lists:nth(2, Lines)),
	Rups = [L || L <- Lines, binary:match(L, <<"rup ">>) =:= {0,4}],
	?assert(length(Rups) > 100),
	%% hints on the clause-only proof, and the contradiction last
	?assert(lists:all(fun(L) -> binary:match(L, <<";">>) =/= nomatch end, Rups)),
	?assertNotEqual(nomatch, binary:match(hd(Rups), <<"; ">>)),
	?assertEqual(<<"rup >= 1 ;">>, binary:part(lists:last(Rups), 0, 10)),
	Conclusion = list_to_binary(io_lib:format("conclusion UNSAT : ~w", [N + length(Rups)])),
	?assert(lists:member(Conclusion, Lines)),
	?assertEqual(<<"end pseudo-Boolean proof">>, lists:last(Lines))
    end}.

%% under --ops pb the cardinalities are rules: they come out as
%% constraints of the OPB, and a step that rests on a rule's
%% propagation carries no hints
veripb_rules_test_() ->
    {timeout, 60, fun() ->
	Base = varp_tc:tmpfile("proof_veripb_pb"),
	T = "([A p=1..5] [EQ 1, h=1..4] P(p,h)) && ([A h=1..4] [LTE 1, p=1..5] P(p,h))",
	{?INCONSISTENT,_,_} = varp_tc:run(T, [{satisfy,[]},{backjump,[]}],
					  #{proof_output => memory, veripb => Base, ops => pb}),
	{ok, Opb} = file:read_file(Base ++ ".opb"),
	Constraints = [L || L <- string:split(Opb, "\n", all), L =/= <<>>, binary:first(L) =/= $*],
	%% a rule with a bound above 1, or a negative coefficient: not a clause
	?assert(lists:any(fun(L) -> binary:match(L, <<">= 1 ;">>) =:= nomatch end, Constraints)),
	{ok, Pbp} = file:read_file(Base ++ ".pbp"),
	Lines = [L || L <- string:split(Pbp, "\n", all), L =/= <<>>],
	?assertEqual(list_to_binary(io_lib:format("f ~w", [length(Constraints)])), lists:nth(2, Lines)),
	Rups = [L || L <- Lines, binary:match(L, <<"rup ">>) =:= {0,4}],
	?assert(length(Rups) > 0),
	?assertEqual(<<"rup >= 1 ;">>, binary:part(lists:last(Rups), 0, 10))
    end}.

%% validate: the text and the binary log read back and replayed on
%% the formula built from the same file; a log of another formula
%% is refused
validate_test_() ->
    {timeout, 120, fun() ->
	Dir = varp_tc:tmpdir(),
	Pigeon = filename:join(varp_tc:formula_dir("varp"), "pigeon.varp"),
	{0, _} = varp_tc:cli(["--proof-output", "text", "--outdir", Dir,
			      "--proof-file", "pv.drup", "sat", "bj", "n=6", Pigeon]),
	{0, Out1} = varp_tc:cli(["validate", "-t", "text", "-f", filename:join(Dir, "pv.drup"),
			       "n=6", Pigeon]),
	?assertMatch({match, _}, re:run(Out1, "VALIDATED")),
	?assertMatch({match, _}, re:run(Out1, "153 learnt clauses")),
	{0, _} = varp_tc:cli(["--proof-output", "binary", "--outdir", Dir,
			      "--proof-file", "pv.bin", "sat", "bj", "n=6", Pigeon]),
	{0, Out2} = varp_tc:cli(["validate", "-t", "binary", "-f", filename:join(Dir, "pv.bin"),
			       "n=6", Pigeon]),
	?assertMatch({match, _}, re:run(Out2, "VALIDATED")),
	{_, Out3} = varp_tc:cli(["validate", "-t", "text", "-f", filename:join(Dir, "pv.drup"),
			       "n=7", Pigeon]),
	?assertMatch({match, _}, re:run(Out3, "INVALID")),
	%% a step inserted by hand: not derivable
	{ok, Log} = file:read_file(filename:join(Dir, "pv.drup")),
	ok = file:write_file(filename:join(Dir, "pv_bad.drup"), [<<"P(1,1) P(1,2) 0\n">>, Log]),
	{_, Out4} = varp_tc:cli(["validate", "-t", "text", "-f", filename:join(Dir, "pv_bad.drup"),
			       "n=6", Pigeon]),
	?assertMatch({match, _}, re:run(Out4, "1 not derivable"))
    end}.
