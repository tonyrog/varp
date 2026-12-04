%%% SAT engine (c_src/varp_nif.c) self test plus a few direct checks.
-module(varp_nif_tests).

-include_lib("eunit/include/eunit.hrl").
-include("varp.hrl").

nif_library_test_() ->
    {timeout, 900, fun() -> ?assertEqual(ok, varp_nif_test:all()) end}.

new_test() ->
    Vp = varp_nif:new(#{}),
    ?assert(is_reference(Vp)),
    ?assertEqual(0, varp:get_number_of_variables(Vp)).

add_variables_test() ->
    Vp = varp_nif:new(#{}),
    ?assertEqual(1, varp_nif:add_variable(Vp)),
    ?assertEqual({2,11}, varp_nif:add_variables(Vp, 10)),
    ?assertEqual(11, varp:get_number_of_variables(Vp)).

%% variables are "used" by default since the symbol handling moved
%% into the nif
default_is_used_test() ->
    Vp = varp_nif:new(#{}),
    {1,3} = varp_nif:add_variables(Vp, 3),
    ?assert(varp_nif:isused(Vp, 1)),
    Vp2 = varp_nif:new(#{}),
    {1,3} = varp_nif:add_variables(Vp2, 3, _IsAtom=false, _IsUsed=false),
    ?assertNot(varp_nif:isused(Vp2, 1)).

symbol_test() ->
    Vp = varp_nif:new(#{}),
    X = varp_nif:add_variable(Vp, true),
    varp_nif:add_symbol(Vp, {<<"A">>,[]}, X, bool),
    ?assertEqual({bool,X}, varp_nif:find_symbol(Vp, {<<"A">>,[]})),
    ?assertEqual(false, varp_nif:find_symbol(Vp, {<<"B">>,[]})).

clause_and_bcp_test() ->
    Vp = varp_nif:new(#{}),
    {1,2} = varp_nif:add_variables(Vp, 2),
    %% (1) and (-1 or 2)  =>  1 and 2 must be true
    varp_circuit:clause(Vp, [1]),
    varp_circuit:clause(Vp, [-1,2]),
    ?assertEqual(true, varp_nif:bcp(Vp)),
    ?assertEqual(true, varp_nif:bound(Vp, 1)),
    ?assertEqual(true, varp_nif:bound(Vp, 2)).

%% adding a clause that is already falsified is reported as a throw
contradiction_test() ->
    Vp = varp_nif:new(#{}),
    {1,1} = varp_nif:add_variables(Vp, 1),
    ?assertEqual(true, varp_circuit:clause(Vp, [1])),
    ?assertThrow(contradiction, varp_circuit:clause(Vp, [-1])),
    %% a fresh instance, x and (y or z) and (not y) and (not z)
    Vp2 = varp_nif:new(#{}),
    {1,3} = varp_nif:add_variables(Vp2, 3),
    varp_circuit:clause(Vp2, [2,3]),
    varp_circuit:clause(Vp2, [-2]),
    varp_circuit:clause(Vp2, [-3]),
    ?assertEqual(false, varp_nif:bcp(Vp2)).

%% every configuration flag must have a well defined default, an
%% uninitialised one shows up here as a badarg or a random value
default_option_test() ->
    Vp = varp_nif:new(#{}),
    lists:foreach(
      fun({Key,Expected}) ->
	      ?assertEqual({Key,Expected}, {Key,varp_nif:getopt(Vp,Key)})
      end,
      [{xref,false},{hash,false},{icase,false},{decay,0.0},
       {use_phase,false},{seed,0},{qtype,lifo}]).

%% a clone is a copy of the variables, the clauses, the level 0
%% bindings, the symbols, the options and the variable order, and
%% searching in the clone leaves the original alone
clone_test() ->
    Vp = varp_nif:new(#{}),
    {1,4} = varp_nif:add_variables(Vp, 4),
    varp_nif:add_symbol(Vp, {<<"A">>,[]}, 1, bool),
    varp_circuit:clause(Vp, [1,2]),
    varp_circuit:clause(Vp, [-1,3]),
    varp_circuit:clause(Vp, [-2,3]),
    varp_circuit:clause(Vp, [4]),       %% a level 0 binding
    ?assertEqual(true, varp_nif:bcp(Vp)),
    ok = varp_nif:setopt(Vp, partial, true),
    varp_nif:order_first(Vp, [3]),
    Order = varp:order_all(Vp),
    ?assertEqual(3, hd(Order)),
    W = varp_nif:clone(Vp, #{level => 0}),
    ?assertEqual(varp:get_number_of_variables(Vp), varp:get_number_of_variables(W)),
    ?assertEqual(varp_nif:getstat(Vp, number_of_clauses), varp_nif:getstat(W, number_of_clauses)),
    %% the clone continues the counters, so a stat difference stays positive
    ?assertEqual(varp_nif:getstat(Vp, bcp_counter), varp_nif:getstat(W, bcp_counter)),
    ?assertEqual(1, varp_nif:getstat(W, number_of_bound_variables)),
    ?assertEqual(true, varp_nif:value(W, 4)),
    ?assertEqual(0, varp_nif:variable_info(W, 4, level)),
    ?assertEqual({bool,1}, varp_nif:find_symbol(W, {<<"A">>,[]})),
    ?assertEqual(true, varp_nif:getopt(W, partial)),
    ?assertEqual(Order, varp:order_all(W)),
    %% a bad clone option is refused, not ignored
    ?assertError(badarg, varp_nif:clone(Vp, #{nonsense => 1})),
    %% search in the clone: 1 forces 3, the original keeps 1 unbound
    varp_nif:push(W),
    ?assertEqual(true, varp_nif:bind(W, 1)),
    ?assertEqual(true, varp_nif:bcp(W)),
    ?assertEqual(true, varp_nif:value(W, 3)),
    ?assertEqual(undefined, varp_nif:value(Vp, 1)),
    ?assertEqual(0, varp_nif:level(Vp)).

%% clones of a built formula solve it in processes of their own and
%% find the same model as the original
clone_solve_test_() ->
    {timeout, 60,
     fun() ->
	     {ok, Text} = file:read_file(filename:join(varp_tc:formula_dir("varp"), "send_more.varp")),
	     {continue, [], Bs} =
		 varp_tc:quiet(fun() -> varp_tc:run(binary_to_list(Text), [{satisfy,[]}]) end),
	     Vp = Bs#bs.vp,
	     [{varp_backjump, Param}] = varp:parse_do([{backjump,[]}]),
	     Self = self(),
	     [spawn_link(fun() ->
				 W = varp_nif:clone(Vp, #{level => 0, set => [alpha,beta,gamma,delta]}),
				 R = varp_tc:quiet(fun() -> varp_backjump:run(Bs#bs{vp = W}, Param) end),
				 Self ! {clone, I, R}
			 end) || I <- [1,2]],
	     Clones = [receive {clone, I, R} -> R end || I <- [1,2]],
	     ?assertEqual(0, varp_nif:level(Vp)),
	     {continue, [Model], _} = varp_tc:quiet(fun() -> varp_backjump:run(Bs, Param) end),
	     [?assertEqual({continue, [Model]}, {R, Ms}) || {R, Ms, _} <- Clones]
     end}.

%% A pseudo-Boolean rule (sum a_i*l_i >= c): propagation, a conflict the
%% analysis learns from, the slack back on pop, the degenerate forms,
%% deletion and the clone's copy
rule_test() ->
    Vp = varp_nif:new(#{}),
    [A, B, C, D] = [varp_nif:add_variable(Vp) || _ <- [1, 2, 3, 4]],
    ?assertEqual({true, 0}, varp_nif:add_rule(Vp, [{2, A}, {2, B}, {1, C}], 3)),
    ?assertMatch(#{c := 3, slack := 5, terms := [{2, _}, {2, _}, {1, _}]},
		 varp_nif:get_rule(Vp, 0)),
    %% B false: 2A + C >= 3 needs both
    varp_nif:push(Vp),
    ?assert(varp_nif:decide(Vp, -B)),
    ?assertEqual(true, varp_nif:bcp(Vp)),
    ?assertEqual({true, true}, {varp_nif:value(Vp, A), varp_nif:value(Vp, C)}),
    ?assertEqual(3, maps:get(slack, varp_nif:get_rule(Vp, 0))),
    varp_nif:pop(Vp),
    ?assertEqual(undefined, varp_nif:value(Vp, A)),
    ?assertEqual(5, maps:get(slack, varp_nif:get_rule(Vp, 0))),
    %% D -> !A and !B: the rule conflicts, the analysis learns !D
    {true, _} = varp_nif:add_clause(Vp, [-D, -B]),
    {true, _} = varp_nif:add_clause(Vp, [-D, -A]),
    varp_nif:push(Vp),
    ?assert(varp_nif:decide(Vp, D)),
    ?assertEqual(false, varp_nif:bcp(Vp)),
    CC = varp_nif:conflicting_clause(Vp, 0),
    ?assertEqual([A, B, C], lists:sort(varp_nif:get_clause(Vp, CC))),
    L = varp_nif:conflict(Vp, 0, CC),
    ?assertEqual([-D], varp_nif:get_clause(Vp, L)),
    varp_nif:pop(Vp),
    ?assertEqual(5, maps:get(slack, varp_nif:get_rule(Vp, 0))),
    %% the forms that are no rule: a clause, a unit, true, false
    ?assertMatch({true, _}, varp_nif:add_rule(Vp, [{1, A}, {1, B}], 1)),
    %% 3C + D >= 3 is a rule (D alone is not enough) that implies C at once
    ?assertMatch({true, _}, varp_nif:add_rule(Vp, [{3, C}, {1, D}], 3)),
    ?assertEqual(true, varp_nif:value(Vp, C)),
    ?assertEqual(true, varp_nif:add_rule(Vp, [{2, C}, {1, D}], 2)),  %% C is a fact: true
    ?assertEqual(true, varp_nif:add_rule(Vp, [{1, A}], 0)),
    ?assertEqual(false, varp_nif:add_rule(Vp, [{1, A}, {1, B}], 3)),
    %% -2A + 3B >= 1 is 2!A + 3B >= 3, and B is a fact at once
    {true, R} = varp_nif:add_rule(Vp, [{-2, A}, {3, B}], 1),
    ?assertMatch(#{c := 3, terms := [{3, _}, {2, _}]}, varp_nif:get_rule(Vp, R)),
    ?assertEqual(true, varp_nif:value(Vp, B)),
    ?assertEqual(3, varp_nif:rule_count(Vp)),
    ?assert(varp_nif:del_rule(Vp, 0)),
    ?assertEqual(false, varp_nif:get_rule(Vp, 0)),
    ?assertEqual(false, varp_nif:del_rule(Vp, 0)),
    W = varp_nif:clone(Vp, #{}),
    ?assertEqual(3, varp_nif:rule_count(W)),
    ?assertEqual(varp_nif:get_rule(Vp, R), varp_nif:get_rule(W, R)).

%% The equality rule and its column propagator (varp_nif:add_eq_rule):
%% the primitive steps one at a time
eq_rule_test() ->
    Vp = varp_nif:new(#{}),
    %% x0 + 2x1 + y0 + 2y1 = z0 + 2z1 + 4c, the parity hole of doc/PB.md:
    %% x0 = y0 = 1 gives z0 = 0 from column 0 alone
    [X0, X1, Y0, Y1, Z0, Z1, Cy] = [varp_nif:add_variable(Vp) || _ <- lists:seq(1, 7)],
    Sum = [{1, X0}, {2, X1}, {1, Y0}, {2, Y1}, {-1, Z0}, {-2, Z1}, {-4, Cy}],
    ?assertEqual({true, 0}, varp_nif:add_eq_rule(Vp, Sum, 0, true)),
    %% normalised: -a*l is a*!l with the bound moved, so c = 7; the sum of
    %% the coefficients is 13, four columns
    ?assertMatch(#{eq := true, g := true, c := 7, columns := 4, undef := 7, sum := 0},
		 varp_nif:get_rule(Vp, 0)),
    varp_nif:push(Vp),
    ?assert(varp_nif:decide(Vp, X0)),
    ?assertEqual(true, varp_nif:bcp(Vp)),
    ?assertEqual(undefined, varp_nif:value(Vp, Z0)),
    varp_nif:push(Vp),
    ?assert(varp_nif:decide(Vp, Y0)),
    ?assertEqual(true, varp_nif:bcp(Vp)),
    ?assertEqual(false, varp_nif:value(Vp, Z0)),
    ?assertEqual(undefined, varp_nif:value(Vp, Z1)),
    %% and the counters go back
    varp_nif:pop(Vp),
    ?assertEqual(undefined, varp_nif:value(Vp, Z0)),
    ?assertMatch(#{undef := 6, sum := 1}, varp_nif:get_rule(Vp, 0)),
    varp_nif:pop(Vp),
    ?assertMatch(#{undef := 7, sum := 0}, varp_nif:get_rule(Vp, 0)),
    %% the top: x1 = y1 = 1 is a left side of at least 4, so the carry
    %% c = 1 whatever the rest (a bound, not a bit)
    varp_nif:push(Vp),
    ?assert(varp_nif:decide(Vp, X1)),
    ?assertEqual(true, varp_nif:bcp(Vp)),
    ?assertEqual(undefined, varp_nif:value(Vp, Cy)),
    varp_nif:push(Vp),
    ?assert(varp_nif:decide(Vp, Y1)),
    ?assertEqual(true, varp_nif:bcp(Vp)),
    ?assertEqual(true, varp_nif:value(Vp, Cy)),
    ?assertEqual(0, varp_nif:implication_clause(Vp, Cy) band 16#1FFFFFFF),  %% the rule
    varp_nif:pop(Vp),
    %% and the other way: x1 = 1 and c = 0 leave at most 3 for y1 = 0
    varp_nif:push(Vp),
    ?assert(varp_nif:decide(Vp, -Cy)),
    ?assertEqual(true, varp_nif:bcp(Vp)),
    ?assertEqual(false, varp_nif:value(Vp, Y1)),
    varp_nif:pop(Vp), varp_nif:pop(Vp),
    %% a conflict: D -> x1, y1 and !c cannot be, and the analysis learns !D
    Dd = varp_nif:add_variable(Vp),
    {true, _} = varp_nif:add_clause(Vp, [-Dd, X1]),
    {true, _} = varp_nif:add_clause(Vp, [-Dd, Y1]),
    {true, _} = varp_nif:add_clause(Vp, [-Dd, -Cy]),
    varp_nif:push(Vp),
    ?assert(varp_nif:decide(Vp, Dd)),
    ?assertEqual(false, varp_nif:bcp(Vp)),
    CC = varp_nif:conflicting_clause(Vp, 0),
    L = varp_nif:conflict(Vp, 0, CC),
    ?assertEqual([-Dd], varp_nif:get_clause(Vp, L)),
    varp_nif:pop(Vp),
    ?assertMatch(#{undef := 7, sum := 0}, varp_nif:get_rule(Vp, 0)),

    %% bounds, not bits: 3*X = Y over 3 bits with Y < 4 bounds X at once
    %% (Y = 2y1 + y0, X = 4x2 + 2x1 + x0: 3X - Y = 0)
    Wp = varp_nif:new(#{}),
    [A0, A1, A2, B0, B1, B2] = [varp_nif:add_variable(Wp) || _ <- lists:seq(1, 6)],
    {true, _} = varp_nif:add_eq_rule(Wp, [{3, A0}, {6, A1}, {12, A2}, {-1, B0}, {-2, B1}, {-4, B2}], 0, true),
    varp_nif:push(Wp),
    ?assert(varp_nif:decide(Wp, -B2)),
    ?assertEqual(true, varp_nif:bcp(Wp)),
    ?assertEqual(false, varp_nif:value(Wp, A2)),     %% 3X < 4 so X < 2
    ?assertEqual(false, varp_nif:value(Wp, A1)),
    varp_nif:pop(Wp),

    %% the guard: g <-> X = 5 over 3 bits
    Gp = varp_nif:new(#{}),
    [G, V0, V1, V2] = [varp_nif:add_variable(Gp) || _ <- lists:seq(1, 4)],
    {true, 0} = varp_nif:add_eq_rule(Gp, [{1, V0}, {2, V1}, {4, V2}], 5, G),
    %% g true: the bits follow
    varp_nif:push(Gp),
    ?assert(varp_nif:decide(Gp, G)),
    ?assertEqual(true, varp_nif:bcp(Gp)),
    ?assertEqual({true, false, true},
		 {varp_nif:value(Gp, V0), varp_nif:value(Gp, V1), varp_nif:value(Gp, V2)}),
    varp_nif:pop(Gp),
    %% a bit off 5 makes g false
    varp_nif:push(Gp),
    ?assert(varp_nif:decide(Gp, V1)),
    ?assertEqual(true, varp_nif:bcp(Gp)),
    ?assertEqual(false, varp_nif:value(Gp, G)),
    varp_nif:pop(Gp),
    %% all bits at 5 make g true
    varp_nif:push(Gp),
    ?assert(varp_nif:decide(Gp, V0)),
    ?assertEqual(true, varp_nif:bcp(Gp)),
    ?assertEqual(undefined, varp_nif:value(Gp, G)),
    varp_nif:push(Gp),
    ?assert(varp_nif:decide(Gp, -V1)),
    ?assertEqual(true, varp_nif:bcp(Gp)),
    varp_nif:push(Gp),
    ?assert(varp_nif:decide(Gp, V2)),
    ?assertEqual(true, varp_nif:bcp(Gp)),
    ?assertEqual(true, varp_nif:value(Gp, G)),
    varp_nif:pop(Gp), varp_nif:pop(Gp), varp_nif:pop(Gp),
    %% g false: the last bit is kept off 5
    varp_nif:push(Gp),
    ?assert(varp_nif:decide(Gp, -G)),
    ?assertEqual(true, varp_nif:bcp(Gp)),
    varp_nif:push(Gp),
    ?assert(varp_nif:decide(Gp, V0)),
    ?assertEqual(true, varp_nif:bcp(Gp)),
    varp_nif:push(Gp),
    ?assert(varp_nif:decide(Gp, V2)),
    ?assertEqual(true, varp_nif:bcp(Gp)),
    ?assertEqual(true, varp_nif:value(Gp, V1)),
    varp_nif:pop(Gp), varp_nif:pop(Gp), varp_nif:pop(Gp),
    %% and its reason holds up in the analysis: E -> !g, v0, v2, !v1 learns !E
    E = varp_nif:add_variable(Gp),
    [{true, _} = varp_nif:add_clause(Gp, Cl)
     || Cl <- [[-E, -G], [-E, V0], [-E, V2], [-E, -V1]]],
    varp_nif:push(Gp),
    ?assert(varp_nif:decide(Gp, E)),
    ?assertEqual(false, varp_nif:bcp(Gp)),
    ?assertEqual([-E], varp_nif:get_clause(Gp, varp_nif:conflict(Gp, 0, varp_nif:conflicting_clause(Gp, 0)))),
    varp_nif:pop(Gp),

    %% the reason is minimal: with v0 decided (and right for 5) at a
    %% level of its own, E -> g and E -> v1 conflicts in bit 1 alone, so
    %% the learnt clause is !E and does not drag v0 along
    E2 = varp_nif:add_variable(Gp),
    [{true, _} = varp_nif:add_clause(Gp, Cl) || Cl <- [[-E2, G], [-E2, V1]]],
    varp_nif:push(Gp),
    ?assert(varp_nif:decide(Gp, V0)),
    ?assertEqual(true, varp_nif:bcp(Gp)),
    varp_nif:push(Gp),
    ?assert(varp_nif:decide(Gp, E2)),
    ?assertEqual(false, varp_nif:bcp(Gp)),
    ?assertEqual([-E2], varp_nif:get_clause(Gp, varp_nif:conflict(Gp, 0, varp_nif:conflicting_clause(Gp, 0)))),
    varp_nif:pop(Gp), varp_nif:pop(Gp),
    %% decided by the bounds: nothing stored, the guard bound
    H = varp_nif:add_variable(Gp),
    ?assertEqual(true, varp_nif:add_eq_rule(Gp, [{1, V0}, {2, V1}], 7, H)),
    ?assertEqual(false, varp_nif:value(Gp, H)),
    ?assertEqual(false, varp_nif:add_eq_rule(Gp, [{1, V0}, {2, V1}], 7, true)),
    ?assertEqual(true, varp_nif:add_eq_rule(Gp, [{1, V0}, {2, V1}], 3, true)),
    ?assertEqual({true, true}, {varp_nif:value(Gp, V0), varp_nif:value(Gp, V1)}),
    ?assertEqual(1, varp_nif:rule_count(Gp)),
    %% a clone has it, with the counters over the clone's values
    Cp = varp_nif:clone(Gp, #{}),
    ?assertEqual(varp_nif:get_rule(Gp, 0), varp_nif:get_rule(Cp, 0)),
    ?assert(varp_nif:del_rule(Gp, 0)),
    ?assertEqual(false, varp_nif:get_rule(Gp, 0)).

%% Substitution (saturate's [X/Y]) rewrites the rules as it does the
%% clauses: Y's term becomes X's, merged when X is a term already
subst_rule_test() ->
    Vp = varp_nif:new(#{xref => true}),
    [A, B, C, D, G] = [varp_nif:add_variable(Vp) || _ <- lists:seq(1, 5)],
    {true, 0} = varp_nif:add_rule(Vp, [{2, A}, {2, B}, {1, C}], 3),
    {true, 1} = varp_nif:add_eq_rule(Vp, [{1, A}, {2, B}, {4, C}], 5, G),
    %% [D/C]: C is replaced by D everywhere
    ?assert(varp_nif:subst(Vp, D, C)),
    ?assertEqual([{2, A}, {2, B}, {1, D}], maps:get(terms, varp_nif:get_rule(Vp, 0))),
    ?assertEqual([{4, D}, {2, B}, {1, A}], maps:get(terms, varp_nif:get_rule(Vp, 1))),
    %% and the rules work over D: g true forces D (5 = 4 + 1)
    varp_nif:push(Vp),
    ?assert(varp_nif:decide(Vp, G)),
    ?assertEqual(true, varp_nif:bcp(Vp)),
    ?assertEqual({true, true, false},
		 {varp_nif:value(Vp, D), varp_nif:value(Vp, A), varp_nif:value(Vp, B)}),
    varp_nif:pop(Vp),
    %% [A/B] merges: 2A + 2A + D >= 3 is 4A + D >= 3, saturated 3A + D >= 3,
    %% and A + 2A + 4D = 5 is 3A + 4D = 5
    ?assert(varp_nif:subst(Vp, A, B)),
    ?assertMatch(#{terms := [{3, _}, {1, _}], c := 3}, varp_nif:get_rule(Vp, 0)),
    ?assertEqual([{3, A}, {1, D}], maps:get(terms, varp_nif:get_rule(Vp, 0))),
    ?assertMatch(#{terms := [{4, _}, {3, _}], c := 5}, varp_nif:get_rule(Vp, 1)),
    ?assertEqual([{4, D}, {3, A}], maps:get(terms, varp_nif:get_rule(Vp, 1))),
    %% 3A + D >= 3 with D false forces A; 3A + 4D = 5 can never be: g is false
    ?assertEqual(false, varp_nif:value(Vp, G)),
    varp_nif:push(Vp),
    ?assert(varp_nif:decide(Vp, -D)),
    ?assertEqual(true, varp_nif:bcp(Vp)),
    ?assertEqual(true, varp_nif:value(Vp, A)),
    varp_nif:pop(Vp),
    %% [!A/D] in the >= rule: 3A + !A >= 3 is 2A + 1 >= 3, A a fact
    ?assert(varp_nif:subst(Vp, -A, D)),
    ?assertEqual(true, varp_nif:value(Vp, A)).

%% subscribe/2 reports every permanent binding to the caller,
%% unsubscribe/1 stops it (a backjump that has blocked a model does so)
unsubscribe_test() ->
    Vp = varp_nif:new(#{}),
    [A, B] = varp_circuit:vars(Vp, 2),
    ok = varp_nif:subscribe(Vp, variable),
    true = varp_nif:add_clause(Vp, [A]),
    true = varp_nif:bcp(Vp),
    receive {varp, Fact, _} -> ?assertEqual(A, Fact)
    after 1000 -> error(no_report)
    end,
    ok = varp_nif:unsubscribe(Vp),
    true = varp_nif:add_clause(Vp, [-B]),
    true = varp_nif:bcp(Vp),
    receive {varp, _, _} = M -> error({reported, M})
    after 200 -> ok
    end,
    ?assertEqual(false, varp_nif:value(Vp, B)).
