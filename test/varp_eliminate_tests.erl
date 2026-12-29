%%% --eliminate: Gaussian elimination over the linear equations of
%%% the top-level conjunction (varp_eliminate), the models unchanged
-module(varp_eliminate_tests).
-include_lib("eunit/include/eunit.hrl").

models(T) -> varp_tc:models(T, #{eliminate => true}).
models(T, Opts) -> varp_tc:models(T, Opts#{eliminate => true}).

same(T) ->
    Plain = varp_tc:models(T),
    ?assertEqual(Plain, models(T)),
    ?assertEqual(Plain, models(T, #{ops => pb})),
    Plain.

%% a dense system of full rank: constants before the search
dense_test() ->
    T = "declare X:4, Y:4, Z:4;"
	"(3*X + 2*Y + Z == 25) && (X + 4*Y + 2*Z == 25) && (2*X + Y + 3*Z == 25)",
    [M] = same(T),
    ?assertEqual([{"X",5},{"Y",3},{"Z",4}], M).

%% rank below the number of variables: the free variables are searched
underdetermined_test() ->
    Ms = same("declare X:3, Y:3, Z:3; (X + Y + Z == 7) && (X + 2*Y + 3*Z == 12)"),
    ?assert(length(Ms) > 1),
    ?assertEqual([], same("declare X:3, Y:3; (X + Y == 3) && (X + Y == 4)")),
    %% redundant equations are dropped, nothing else changes
    same("declare X:3, Y:3; (X + Y == 3) && (2*X + 2*Y == 6) && (X - Y == 1)").

%% signed vectors, negative constants and subtraction
signed_test() ->
    same("declare X:5/signed, Y:5/signed; (X - Y == -(3)) && (X + Y == -(5))"),
    same("declare X:4/signed, Y:4/signed, Z:4/signed; (X - 2*Y + Z == 0) && (X + Y - Z == -(2))").

%% booleans are 0/1 variables of the system
bool_test() ->
    same("declare A, B, C, X:3; (X + A + B == 5) && (A + B + C == 2) && (X - C == 2)"),
    same("declare A, B, C; (A + B == 1) && (B + C == 1) && (A + C == 2)").

%% indexed variables under a quantifier, defines as coefficients
quantified_test() ->
    T = "declare X(i):4; define K 2;"
	"([A i=1..3] (X(i) + X(i+1) == K*i + 3)) && (X(1) + X(4) == 6)",
    same(T),
    same("declare X(i):3; ([A i=1..3, j=1..3, i < j] (X(i) + X(j) == i + j))"
	 " && (X(1) + X(2) + X(3) == 6)").

%% conjuncts that are not linear equations are left where they are,
%% the equations among them still eliminated
mixed_test() ->
    same("declare X:4, Y:4, Z:4; (X*Y == 12) && (X + Y == 7) && (X + Y + Z == 10) && (Z > 1)"),
    same("declare X:4, Y:4; (X + Y == 7) && (X == 3 || Y == 3) && (2*X + Y == 10)").

%% a single equation is not touched, a system under a disjunction neither
untouched_test() ->
    same("declare X:4, Y:4; X + Y == 7"),
    same("declare X:3, Y:3; (X + Y == 3 && X - Y == 1) || (X == 0 && Y == 0)").

%% the row reduction itself
rref_test() ->
    X = {<<"X">>,[]}, Y = {<<"Y">>,[]}, Z = {<<"Z">>,[]},
    Rows = [{#{X => 1, Y => 1}, 3}, {#{X => 1, Y => -1}, 1}],
    ?assertEqual([{X, #{X => 1}, 2}, {Y, #{Y => 1}, 1}],
		 varp_eliminate:rref(Rows, [X, Y])),
    ?assertEqual(inconsistent,
		 varp_eliminate:rref([{#{X => 1, Y => 1}, 3}, {#{X => 2, Y => 2}, 7}], [X, Y])),
    %% a free variable stays in every pivot row, the pivots are gone from each other
    [{X, TX, _}, {Y, TY, _}] =
	varp_eliminate:rref([{#{X => 1, Y => 1, Z => 1}, 7}, {#{X => 1, Y => 2, Z => 3}, 12}], [X, Y, Z]),
    ?assertEqual([X, Z], lists:sort(maps:keys(TX))),
    ?assertEqual([Y, Z], lists:sort(maps:keys(TY))).

%% the point of it: a dense 8 x 8 system is solved by propagation
%% alone under the rule encoding, where the search alone does not
%% finish in a minute
dense8_test_() ->
    {timeout, 60, fun() ->
	Xs = [217, 30, 63, 114, 31, 203, 25, 113],
	Co = [[6,3,2,5,1,5,4,5],[2,6,7,1,3,1,6,3],[3,7,4,4,6,2,5,3],[5,1,3,7,3,1,3,2],
	      [5,6,1,1,6,7,3,7],[7,7,6,4,7,2,2,2],[5,3,1,1,2,3,4,7],[7,1,2,1,4,1,2,2]],
	Eq = fun(Cs) ->
		     "(" ++ lists:join(" + ", [io_lib:format("~w*X~w", [C, J])
					       || {C,J} <- lists:zip(Cs, lists:seq(0,7))])
			 ++ io_lib:format(" == ~w)", [lists:sum([C*X || {C,X} <- lists:zip(Cs, Xs)])])
	     end,
	T = lists:flatten(["declare ", lists:join(", ", [io_lib:format("X~w:8", [J]) || J <- lists:seq(0,7)]),
			   "; ", lists:join(" && ", [Eq(Cs) || Cs <- Co])]),
	%% satisfy alone decides it: no search plugin at all
	{_, [M], _} = varp_tc:run(T, [{satisfy,[]}], #{eliminate => true, ops => pb}),
	?assertEqual([{"X" ++ integer_to_list(J), X} || {J,X} <- lists:zip(lists:seq(0,7), Xs)],
		     varp_tc:norm_model(M))
    end}.
