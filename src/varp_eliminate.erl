%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2026, Tony Rogvall
%%% @doc
%%%    Gaussian elimination over the linear equations of a formula,
%%%    before the build (--eliminate).
%%%
%%%    The top-level conjunction is searched for equations A == B
%%%    whose sides are linear in the declared integer vectors (uint,
%%%    int, bit and bool, with integer constants and defines as the
%%%    coefficients), also under an [A ...] quantifier.  Those
%%%    equations are one system over the vectors, not over their
%%%    bits: the vector is the integer the search chooses, and it is
%%%    the integer that solves the system.  The system is brought to
%%%    reduced row echelon form by fraction-free elimination (every
%%%    row stays integer, divided by its gcd), and the rows replace
%%%    the equations in the formula:
%%%
%%%        a*X_p + b_1*Y_1 + ... + b_k*Y_k == C
%%%
%%%    with X_p the pivot of its row and only free variables Y_i
%%%    beside it.  Each pivot occurs in one row, so once the free
%%%    variables are known every pivot follows by one propagation
%%%    step of its row: the system is 0-easy given the free
%%%    variables, whatever its density.  A system of full rank is
%%%    constants before the search starts.  A zero row with a
%%%    nonzero constant is a contradiction and the formula is false.
%%%
%%%    The models are the same: the row set is equivalent to the
%%%    equations over the rationals, hence over the integers in the
%%%    vectors' ranges.  Divisibility (a*X_p = v with a not dividing
%%%    v) is left to the propagation of the row, where it is a
%%%    conflict.  Only equalities take part: inequalities, parity
%%%    and anything non-linear stay where they are.
%%% @end

-module(varp_eliminate).

-export([run/2]).
-export([rref/2]).   %% for the tests

-include("varp.hrl").

%% the formula with its linear equations eliminated, or as it was
run(F, Bs) ->
    case maps:get(eliminate, Bs#bs.option, false) of
	false -> F;
	true -> run_(F, Bs)
    end.

run_(F, Bs) ->
    Cs = conjuncts(F),
    {Eqs, Rest} = collect(Cs, Bs, [], []),
    if length(Eqs) < 2 ->
	    F;
       true ->
	    Vars = variables(Eqs),
	    case rref(Eqs, Vars) of
		inconsistent ->
		    ?info(Bs#bs.option,
			  "eliminate: ~w equations over ~w variables are "
			  "inconsistent\n", [length(Eqs), length(Vars)]),
		    false;
		Rows ->
		    Free = length(Vars) - length(Rows),
		    ?info(Bs#bs.option,
			  "eliminate: ~w equations over ~w variables, rank ~w, "
			  "~w free, ~w redundant\n",
			  [length(Eqs), length(Vars), length(Rows), Free,
			   length(Eqs) - length(Rows)]),
		    [?info(Bs#bs.option, "eliminate:   ~s\n", [format_row(R)])
		     || R <- Rows, length(Rows) =< 32],
		    conjoin(Rest ++ [emit(R) || R <- Rows])
	    end
    end.

%% ------------------------------------------------------------------
%% The conjuncts of the formula and the equations among them
%% ------------------------------------------------------------------

conjuncts({lop,'and',A,B}) -> conjuncts(A) ++ conjuncts(B);
conjuncts({'ALL',Fs}) when is_list(Fs) -> lists:append([conjuncts(F) || F <- Fs]);
conjuncts(F) -> [F].

conjoin([]) -> true;
conjoin([F]) -> F;
conjoin([F|Fs]) -> {lop,'and',F,conjoin(Fs)}.

%% Eqs: rows {Terms, C} for sum(Terms) = C; Rest: the other conjuncts
collect([C|Cs], Bs, Eqs, Rest) ->
    case equations(C, Bs) of
	false -> collect(Cs, Bs, Eqs, [C|Rest]);
	Rows -> collect(Cs, Bs, lists:reverse(Rows, Eqs), Rest)
    end;
collect([], _Bs, Eqs, Rest) ->
    {lists:reverse(Eqs), lists:reverse(Rest)}.

%% the rows of a conjunct, false when it is not a linear equation
equations({lop,eq,A,B}, Bs) ->
    case {lin(A, Bs), lin(B, Bs)} of
	{{TA,CA}, {TB,CB}} ->
	    T = merge(TA, scale(TB, -1)),
	    [{T, CB - CA}];
	_ -> false
    end;
equations({{'ALL',Qs}, F={lop,eq,_,_}}, Bs) ->
    try
	Rows = [equations(F, Bs1) || Bs1 <- bindings(Qs, Bs)],
	case lists:member(false, Rows) of
	    true -> false;
	    false -> lists:append(Rows)
	end
    catch
	_:_ -> false
    end;
equations(_, _Bs) ->
    false.

%% the build states of a quantifier's bindings, in order
bindings([{op,'=',V,D}|Qs], Bs) when is_binary(V) ->
    lists:append([bindings(Qs, Bs#bs{ meta = maps:put(V, Y, Bs#bs.meta) })
		  || Y <- varp_formula:eval_domain(D, Bs)]);
bindings([{op,'=',_V,_D}|_], _Bs) ->
    throw(vector_binding);
bindings([{call,_,_}|_], _Bs) ->
    throw(predicate_binding);
bindings([Cond|Qs], Bs) ->
    case varp_formula:eval_meta(Cond, Bs) of
	true -> bindings(Qs, Bs);
	false -> []
    end;
bindings([], Bs) ->
    [Bs].

%% ------------------------------------------------------------------
%% Linear forms over vector variables: {#{Key => Coef}, Const}
%% ------------------------------------------------------------------

lin({uint,_,V}, _Bs) when is_integer(V) -> {#{}, V};
lin({int,_,V}, _Bs) when is_integer(V) -> {#{}, V};
lin({const,V}, _Bs) when is_integer(V) -> {#{}, V};
lin({lop,add,A,B}, Bs) -> lin2(A, B, 1, Bs);
lin({lop,sub,A,B}, Bs) -> lin2(A, B, -1, Bs);
lin({lop,neg,A}, Bs) ->
    case lin(A, Bs) of
	false -> false;
	{T,C} -> {scale(T, -1), -C}
    end;
lin({lop,mul,A,B}, Bs) ->
    case {lin(A, Bs), lin(B, Bs)} of
	{{TA,CA}, {TB,CB}} when map_size(TA) =:= 0 -> {scale(TB, CA), CA*CB};
	{{TA,CA}, {TB,CB}} when map_size(TB) =:= 0 -> {scale(TA, CB), CA*CB};
	_ -> false
    end;
lin(V={p,P,Args}, Bs) ->
    Arity = length(Args),
    case varp:find_decl(P, Bs#bs.decls, maps:get(icase, Bs#bs.option, false)) of
	{ok,{T,Arity,_Size}} when T =:= uint; T =:= int; T =:= bit; T =:= bool ->
	    try [varp_formula:eval_meta(A, Bs) || A <- Args] of
		Is -> case lists:all(fun erlang:is_integer/1, Is) of
			  true -> {#{ {P,Is} => 1 }, 0};
			  false -> false
		      end
	    catch
		_:_ -> false
	    end;
	{ok,_} ->
	    false;   %% fixpoint, float, a type we do not eliminate
	error ->
	    %% a define or a bound meta variable: its number
	    try varp_formula:eval_meta(V, Bs) of
		I when is_integer(I) -> {#{}, I};
		_ -> false
	    catch
		_:_ -> false
	    end
    end;
lin(_, _Bs) ->
    false.

lin2(A, B, Sign, Bs) ->
    case {lin(A, Bs), lin(B, Bs)} of
	{{TA,CA}, {TB,CB}} -> {merge(TA, scale(TB, Sign)), CA + Sign*CB};
	_ -> false
    end.

scale(T, 0) -> maps:map(fun(_, _) -> 0 end, T), #{};
scale(T, K) -> maps:map(fun(_, C) -> C*K end, T).

merge(TA, TB) ->
    maps:fold(fun(V, C, Acc) ->
		      case maps:get(V, Acc, 0) + C of
			  0 -> maps:remove(V, Acc);
			  C1 -> Acc#{ V => C1 }
		      end
	      end, TA, TB).

%% the variables of the rows, in order of first occurrence
variables(Rows) ->
    lists:reverse(
      lists:foldl(fun({T,_}, Acc) ->
			  lists:foldl(fun(V, A) ->
					      case lists:member(V, A) of
						  true -> A;
						  false -> [V|A]
					      end
				      end, Acc, lists:sort(maps:keys(T)))
		  end, [], Rows)).

%% ------------------------------------------------------------------
%% Fraction-free reduced row echelon form.  Rows: [{Terms, C}].
%% The result is the pivot rows, each with its pivot first in the
%% returned {Pivot, Terms, C}, or inconsistent.
%% ------------------------------------------------------------------

rref(Rows0, Vars) ->
    Rows = [normalize(R) || R <- Rows0],
    rref_(Vars, Rows, []).

rref_([V|Vs], Rows, Pivots) ->
    %% the pivot: among the rows not yet pivots, the one with the
    %% smallest coefficient in V (fewest terms breaks the tie)
    Cands = [{abs(maps:get(V, T)), map_size(T), R}
	     || R={T,_} <- Rows, maps:is_key(V, T)],
    case lists:sort(Cands) of
	[] ->
	    rref_(Vs, Rows, Pivots);   %% V is free
	[{_,_,P}|_] ->
	    Rows1 = [eliminate(V, P, R) || R <- Rows, R =/= P],
	    Pivots1 = [eliminate_pivot(V, P, R) || R <- Pivots],
	    rref_(Vs, Rows1, [{V,P}|Pivots1])
    end;
rref_([], Rows, Pivots) ->
    %% what is left has no variables: zero rows, or a contradiction
    case [R || R={T,C} <- Rows, map_size(T) =:= 0, C =/= 0] of
	[] -> [{V, T, C} || {V,{T,C}} <- lists:reverse(Pivots)];
	_ -> inconsistent
    end.

%% R with V eliminated by the pivot row P (zero in V already: R)
eliminate(V, {TP,CP}, R={TR,CR}) ->
    case maps:get(V, TR, 0) of
	0 -> R;
	B ->
	    A = maps:get(V, TP),
	    normalize({merge(scale(TR, A), scale(TP, -B)), A*CR - B*CP})
    end.

%% in a pivot row {W,R} keep the pivot's sign positive
eliminate_pivot(V, P, {W,R}) -> {W, keep_sign(W, eliminate(V, P, R))}.

keep_sign(W, R={T,C}) ->
    case maps:get(W, T, 1) < 0 of
	true -> {scale(T, -1), -C};
	false -> R
    end.

%% divide a row by the gcd of its entries
normalize({T,C}) ->
    G = maps:fold(fun(_, A, Acc) -> gcd(abs(A), Acc) end, abs(C), T),
    if G > 1 -> {maps:map(fun(_, A) -> A div G end, T), C div G};
       true -> {T,C}
    end.

gcd(A, 0) -> A;
gcd(A, B) -> gcd(B, A rem B).

%% ------------------------------------------------------------------
%% Back to formula text
%% ------------------------------------------------------------------

%% a row as A == B with every coefficient positive, the constant
%% on the side that keeps it so
emit({V, T0, C}) ->
    T = keep_sign(V, {T0,C}),
    {T1,C1} = T,
    Pos = [{A,K} || {K,A} <- maps:to_list(T1), A > 0],
    Neg = [{-A,K} || {K,A} <- maps:to_list(T1), A < 0],
    {L, R} = if C1 >= 0 -> {Pos, Neg ++ [{C1,const}]};
		true -> {Pos ++ [{-C1,const}], Neg}
	     end,
    {lop,eq,side(L),side(R)}.

side([]) -> {uint,1,0};
side(Ts) ->
    [T|Rest] = [term(X) || X <- lists:sort(Ts)],
    lists:foldl(fun(X, Acc) -> {lop,add,Acc,X} end, T, Rest).

term({A,const}) -> literal(A);
term({1,K}) -> var(K);
term({A,K}) -> {lop,mul,literal(A),var(K)}.

var({P,Is}) -> {p,P,[{const,I} || I <- Is]}.

literal(A) when A >= 0 -> {uint, max(1, bits(A)), A}.

bits(0) -> 0;
bits(N) -> 1 + bits(N bsr 1).

format_row({_V, T, C}) ->
    Ts = [case A of
	      1 -> format_var(K);
	      _ -> [integer_to_list(A), "*", format_var(K)]
	  end || {K,A} <- lists:sort(maps:to_list(T))],
    [lists:join(" + ", Ts), " = ", integer_to_list(C)].

format_var({P,[]}) -> P;
format_var({P,Is}) -> [P, "(", lists:join(",", [integer_to_list(I) || I <- Is]), ")"].
