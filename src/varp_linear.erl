%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2026, Tony Rogvall
%%% @doc
%%%    Linear normal form over bit literals: the pseudo-Boolean view
%%%    of the integer arithmetic.
%%%
%%%    A value {T,N,Bits} is the sum 2^i * bit_i (the top bit of an
%%%    int weighs -2^(N-1)), so + - and * by a constant are sums of
%%%    such forms and a comparison is one constraint
%%%
%%%        a_1*x_1 + ... + a_n*x_n  >=  C      (or = C, != C)
%%%
%%%    over variables x_i with integer coefficients.  The formula
%%%    builder notes the form of every linear result it builds
%%%    (varp_formula:operation2/4 and friends call note2/6 ...), so a
%%%    comparison sees X + 3*Z - W rather than the fresh bits of two
%%%    adders, and prints the constraint it would have been as a PB
%%%    rule.  Nothing is encoded here yet: with --pb print|bits the
%%%    circuits are built as before and the rule is printed, which is
%%%    how we see what a PB backend would get before there is one.
%%%
%%%    wrap(E, n) is noted as E mod 2^n: it only prints, in an
%%%    equality against a plain form, since E mod 2^n = Z is
%%%    E = Z + 2^n*c with a new carry c in the real encoding.
%%% @end
-module(varp_linear).

-export([add/2, sub/2, neg/1, scale/2]).
-export([constraint/3, normalize/1, bounds/1]).
-export([linear_term/2, linear_term/3, linear_compare/5, materialize/3]).
-export([assert/4, cardinality/4, lin_of_terms/1, value_of_terms/2]).

-include("varp.hrl").

%% terms: variable (positive) => coefficient; const: the constant
%% term; mod: the value is the sum modulo 2^k (wrap), printing only
-record(lin, { terms = #{} :: #{pos_integer() => integer()},
	       const = 0 :: integer(),
	       mod :: undefined | pos_integer() }).

-define(is_int_type(T), ((T) =:= uint orelse (T) =:= int orelse
			 (T) =:= bit orelse (T) =:= bool)).

%% a linear term under construction: the form at a fixed point scale
%% (0 for integers), a pending float literal at value scale, and
%% whether a fixed point leaf was seen
-record(lf, { lin = #lin{} :: #lin{},
	      scale = 0 :: integer(),
	      flo = 0.0 :: float(),
	      lit = false :: boolean(),     %% nothing but float literals so far
	      fix = false :: boolean() }).
-define(is_special(V), (is_tuple(V) andalso
			(is_tuple(element(1, V)) orelse element(1, V) =:= flo))).

%% ------------------------------------------------------------------
%% Forms
%% ------------------------------------------------------------------

%% LSB first; a signed vector's top bit is negative
from_bits(Xs, Signed) ->
    N = length(Xs),
    {L, _} = lists:foldl(
	       fun(X, {Acc, I}) ->
		       W0 = 1 bsl I,
		       W = if Signed, I =:= N-1 -> -W0; true -> W0 end,
		       {term(Acc, X, W), I+1}
	       end, {#lin{}, 0}, Xs),
    L.

term(L, true, W) -> L#lin{ const = L#lin.const + W };
term(L, false, _W) -> L;
term(L, X, W) when is_integer(X), X > 0 -> add_term(L, X, W);
term(L, X, W) when is_integer(X), X < 0 ->
    %% W * not(x) = W - W*x
    add_term(L#lin{ const = L#lin.const + W }, -X, -W).

add_term(L, V, W) ->
    Ts = L#lin.terms,
    case maps:get(V, Ts, 0) + W of
	0 -> L#lin{ terms = maps:remove(V, Ts) };
	C -> L#lin{ terms = Ts#{ V => C } }
    end.

add(false, _) -> false;
add(_, false) -> false;
add(#lin{ mod = M }, _) when M =/= undefined -> false;
add(_, #lin{ mod = M }) when M =/= undefined -> false;
add(A, B) ->
    L = maps:fold(fun(V, W, Acc) -> add_term(Acc, V, W) end, A, B#lin.terms),
    L#lin{ const = A#lin.const + B#lin.const }.

neg(L) -> scale(L, -1).

sub(A, B) -> add(A, neg(B)).

scale(false, _K) -> false;
scale(#lin{ mod = M }, _K) when M =/= undefined -> false;
scale(_L, 0) -> #lin{};
scale(L, K) ->
    L#lin{ terms = maps:map(fun(_, W) -> W*K end, L#lin.terms),
	   const = L#lin.const * K }.

%% the smallest and largest value of the sum
bounds(#lin{ terms = Ts, const = C }) ->
    maps:fold(fun(_, W, {Lo, Hi}) when W < 0 -> {Lo + W, Hi};
		 (_, W, {Lo, Hi}) -> {Lo, Hi + W}
	      end, {C, C}, Ts).

%% ------------------------------------------------------------------
%% Constraints: {Op, Lin, C} with the constant on the right,
%% Op is '>=' | '=' | '!=', or the atom true | false when decided
%% ------------------------------------------------------------------

constraint(Op, A, B) ->
    case Op of
	'lt'  -> normalize({'>=', dec(sub(B, A))});
	'lte' -> normalize({'>=', sub(B, A)});
	'gt'  -> normalize({'>=', dec(sub(A, B))});
	'gte' -> normalize({'>=', sub(A, B)});
	'eq'  -> normalize({'=', sub(A, B)});
	'='   -> normalize({'=', sub(A, B)});
	'neq' -> normalize({'!=', sub(A, B)})
    end.

dec(false) -> false;
dec(L) -> L#lin{ const = L#lin.const - 1 }.

%% Sum + const Op 0  ==>  Sum Op -const, divided by the gcd of the
%% coefficients (rounding the bound the right way), decided when the
%% bounds of the sum decide it
normalize({_Op, false}) ->
    false;
normalize({Op, L=#lin{ terms = Ts, const = K }}) ->
    C = -K,
    case map_size(Ts) of
	0 ->
	    decide(Op, 0, C);
	_ ->
	    G = maps:fold(fun(_, W, Acc) -> gcd(abs(W), Acc) end, 0, Ts),
	    L1 = L#lin{ terms = maps:map(fun(_, W) -> W div G end, Ts),
			const = 0 },
	    case {Op, C rem G} of
		{'>=', _} -> bounded('>=', L1, ceil_div(C, G));
		{'=', 0} -> bounded('=', L1, C div G);
		{'=', _} -> false;        %% no integer solution
		{'!=', 0} -> bounded('!=', L1, C div G);
		{'!=', _} -> true
	    end
    end.

decide('>=', S, C) -> S >= C;
decide('=', S, C) -> S =:= C;
decide('!=', S, C) -> S =/= C.

bounded(Op, L, C) ->
    {Lo, Hi} = bounds(L),
    case Op of
	'>=' when Lo >= C -> true;
	'>=' when Hi < C -> false;
	'=' when C < Lo; C > Hi -> false;
	'!=' when C < Lo; C > Hi -> true;
	_ -> {Op, L, C}
    end.

gcd(A, 0) -> A;
gcd(A, B) -> gcd(B, A rem B).

ceil_div(A, B) when A >= 0 -> (A + B - 1) div B;
ceil_div(A, B) -> -((-A) div B).

%% ------------------------------------------------------------------
%% --ops pb: the linear normal form of a term, built lazily.
%%
%% linear_term(Term, Bs) walks + - unary minus, * and << by an integer
%% constant without building anything; every other subterm is a leaf,
%% built with varp_formula:bld/2, whose bits become the atoms.  false
%% when the term is not linear (a product of two variables, a float754
%% operand, a float literal times a variable), and the builder takes
%% its usual path.  Fixed point leaves are raw integers at their scale;
%% the operands are aligned to the largest scale as to_raw does, a
%% float literal gets the common scale (the --fixpoint default when
%% nothing else fixes it).  materialize/3 builds the form as one
%% column tree (varp_circuit:weighted_sum), with a negative constant
%% in two's complement at the width the bounds give.
%% ------------------------------------------------------------------
linear_term(T, Bs) ->
    linear_term(undefined, T, Bs).

%% X is the destination of the top level operation, when there is one
linear_term(X, T, Bs) ->
    case lt(T, Bs, X) of
	{value, V, Bs1} -> {value, V, Bs1};
	{lf, #lf{ flo = Flo, lit = true }, Bs1} ->
	    {value, {flo, Flo}, Bs1};      %% a float literal stays one, -0.0 too
	{lf, Lf, Bs1} ->
	    {Form, Scale, Bs2} = finish(Lf, Bs1),
	    {linear, Form, Scale, Bs2}
    end.

%% {lf, Form, Bs} for a linear term, {value, V, Bs} for a built one.
%% A combination that is not linear (a product of two variables, a
%% float754 operand) is built right here from the operands as they
%% are, so nothing is built twice and nothing falls back.
lt(T, Bs) -> lt(T, Bs, undefined).

lt({op,Op,A,B}, Bs, X) when is_atom(Op), Op =/= ',' -> lt({lop,Op,A,B}, Bs, X);
lt({op,Op,A}, Bs, X) when is_atom(Op) -> lt({lop,Op,A}, Bs, X);
lt(T={lop,Op,A,B}, Bs, X) when Op =:= 'add'; Op =:= 'sub' ->
    both(Op, A, B, Bs, fun(La, Lb) -> combine(Op, La, Lb) end, T, X);
lt(T={lop,'mul',A,B}, Bs, X) ->
    case varp_formula:shared(T, Bs) of
	{ok, V} -> from_value(V, Bs);     %% a product built once already
	error ->
    both('mul', A, B, Bs,
	 fun(La, Lb) ->
		 case {int_const(La), int_const(Lb)} of
		     {K, _} when is_integer(K) -> scale_lf(Lb, K);
		     {_, K} when is_integer(K) -> scale_lf(La, K);
		     _ -> false
		 end
	 end, T, X)
    end;
lt(T={lop,'shl',A,B}, Bs, X) ->
    both('shl', A, B, Bs,
	 fun(La, Lb) ->
		 case int_const(Lb) of
		     K when is_integer(K), K >= 0 -> scale_lf(La, 1 bsl K);
		     _ -> false
		 end
	 end, T, X);
%% [SUM](...) and [SUM i=..] F: the terms' forms added, so that a sum
%% of booleans in a comparison is one rule ([SUM](A,B,C) == 2); the
%% whole is built as usual when a term is not linear
lt(T={'SUM', Ys}, Bs, _X) ->
    {Rs, Bs1} = lists:mapfoldl(fun lt_/2, Bs, Ys),
    sum_forms(T, Rs, Bs1);
lt(T={{'SUM', Qs}, F}, Bs, _X) ->
    {Rs, Bs1} = varp_formula:iquant(F, Qs, Bs, fun lt_/2),
    sum_forms(T, Rs, Bs1);
lt({lop,'neg',A}, Bs, X) ->
    case lt(A, Bs) of
	{lf, La, Bs1} -> {lf, scale_lf(La, -1), Bs1};
	{value, V, Bs1} ->
	    {V1, Bs2} = varp_formula:operation1('neg', X, V, Bs1),
	    {value, V1, Bs2}
    end;
lt(W, Bs, _X) when is_integer(W) -> {lf, #lf{ lin = #lin{ const = W } }, Bs};
lt({const,W}, Bs, _X) when is_integer(W) -> {lf, #lf{ lin = #lin{ const = W } }, Bs};
lt(W, Bs, _X) when is_float(W) -> {lf, #lf{ flo = W, lit = true }, Bs};
lt({const,W}, Bs, _X) when is_float(W) -> {lf, #lf{ flo = W, lit = true }, Bs};
%% wrap(E, T) of a linear E: the low N bits of the tree, nothing above
%% is built; an integer into a fixed point target is scaled first as
%% wrap_to does.  Other cases (a non-linear E, a float754 target, a
%% fixed point into an integer) go to wrap_to on the value.
lt(W={p,<<"wrap">>,[E,T]}, Bs, _X) ->
    Type = varp_formula:type_arg(T, Bs),
    case lt(E, Bs) of
	{lf, Lf, Bs1} ->
	    {Form, S, Bs2} = finish(Lf, Bs1),
	    case Type of
		{Ty, N} when is_integer(N), (Ty =:= uint orelse Ty =:= int), S =:= 0 ->
		    from_value_(materialize_wrap(Form, N, Ty, Bs2));
		{{fix,F}, N} when is_integer(N), S =:= F ->
		    from_value_(materialize_wrap(Form, N, {fix,F}, Bs2));
		{{fix,F}, N} when is_integer(N), S =:= 0 ->
		    from_value_(materialize_wrap(scale(Form, 1 bsl F), N, {fix,F}, Bs2));
		_ ->
		    {V, Bs3} = materialize(Form, S, Bs2),
		    from_value_(wrap_value(Type, W, V, Bs3))
	    end;
	{value, V, Bs1} ->
	    from_value_(wrap_value(Type, W, V, Bs1))
    end;
lt(T, Bs, _X) ->
    case varp_formula:expand_define(T, Bs) of
	{ok, Def, Meta} ->
	    %% the body with the arguments bound, in the caller's sum
	    Meta0 = Bs#bs.meta,
	    case lt(Def, Bs#bs{ meta = Meta }) of
		{lf, L, Bs1} -> {lf, L, Bs1#bs{ meta = Meta0 }};
		{value, V, Bs1} -> {value, V, Bs1#bs{ meta = Meta0 }}
	    end;
	false ->
	    {V, Bs1} = varp_formula:bld(T, Bs),
	    from_value(V, Bs1)
    end.

wrap_value(Type, _W, V, Bs) ->
    varp_formula:wrap_to(Type, V, Bs).

from_value_({V, Bs}) -> from_value(V, Bs).

from_value(V, Bs) ->
    case leaf(V) of
	false -> {value, V, Bs};
	Lf -> {lf, Lf, Bs}
    end.

%% both operands; Fun combines two forms or says false, and then the
%% operation is built on the values and shared under its term
both(Op, A, B, Bs, Fun, T, X) ->
    {Ra, Bs1} = lt_(A, Bs),
    {Rb, Bs2} = lt_(B, Bs1),
    case {Ra, Rb} of
	{{lf, La}, {lf, Lb}} ->
	    case Fun(La, Lb) of
		false -> built(Op, T, La, Lb, Bs2, X);
		L -> {lf, L, Bs2}
	    end;
	_ ->
	    built(Op, T, Ra, Rb, Bs2, X)
    end.

sum_forms(T, Rs, Bs) ->
    case lists:all(fun({lf, _}) -> true; (_) -> false end, Rs) of
	true ->
	    {lf, lists:foldl(fun({lf, L}, Acc) -> combine('add', Acc, L) end,
			     #lf{}, Rs), Bs};
	false ->
	    {V, Bs1} = varp_formula:bld(T, Bs),
	    from_value(V, Bs1)
    end.

lt_(T, Bs) ->
    case lt(T, Bs) of
	{lf, L, Bs1} -> {{lf, L}, Bs1};
	{value, V, Bs1} -> {{value, V}, Bs1}
    end.

%% into the destination X when the operation is the top one ("Z = X
%% << K;" takes its width from Z), shared only when it is not
built(Op, T, Ra, Rb, Bs, X) ->
    {Va, Bs1} = val(Ra, Bs),
    {Vb, Bs2} = val(Rb, Bs1),
    case X of
	undefined ->
	    {V, Bs3} = varp_formula:operation2(Op, Va, Vb, Bs2),
	    {value, V, varp_formula:share(T, V, Bs3)};
	_ ->
	    {V, Bs3} = varp_formula:operation2(Op, X, Va, Vb, Bs2),
	    {value, V, Bs3}
    end.

%% an operand as a value: a form is materialised, a lone float
%% literal stays a literal (the fix layer gives it its scale)
val({value, V}, Bs) -> {V, Bs};
val({lf, L}, Bs) -> val(L, Bs);
val(#lf{}=L, Bs) when L#lf.lin =:= #lin{}, L#lf.flo == 0.0, not L#lf.fix ->
    {varp_arith:uconst(0), Bs};
val(#lf{ flo = Flo, lit = true }, Bs) ->
    {{flo, Flo}, Bs};
val(L=#lf{}, Bs) ->
    {Form, Scale, Bs1} = finish(L, Bs),
    materialize(Form, Scale, Bs1).

leaf({T,_N,Bits}) when ?is_int_type(T) ->
    #lf{ lin = from_bits(Bits, T =:= int) };
leaf({{fix,F},_N,Bits}) ->
    #lf{ lin = from_bits(Bits, true), scale = F, fix = true };
leaf({bool,L}) ->
    #lf{ lin = from_bits([L], false) };
leaf({flo,V}) when is_float(V) ->
    #lf{ flo = V, lit = true };     %% sqrt(2) folded: a literal, not fixed point
leaf(_) ->
    false.

%% an integer constant, not a fixed point one and no float
int_const(#lf{ lin = #lin{ terms = Ts, const = K }, flo = Flo, fix = false })
  when map_size(Ts) =:= 0, Flo == 0.0 -> K;
int_const(_) -> false.

%% (no -0.0: a float is compared with == and /= throughout, since
%% -0.0 does not match the pattern 0.0)
scale_lf(L=#lf{ lin = Lin, flo = Flo }, K) ->
    L#lf{ lin = scale(Lin, K), flo = Flo * K }.   %% -0.0 stays -0.0

%% the operands at the larger scale, as to_raw aligns them
combine(Op, La, Lb) ->
    S = erlang:max(La#lf.scale, Lb#lf.scale),
    #lf{ lin = A } = rescale(La, S),
    #lf{ lin = B } = rescale(Lb, S),
    Lin = case Op of
	      'add' -> add(A, B);
	      'sub' -> sub(A, B)
	  end,
    Flo = case Op of
	      'add' -> La#lf.flo + Lb#lf.flo;
	      'sub' -> La#lf.flo - Lb#lf.flo
	  end,
    #lf{ lin = Lin, scale = S, flo = Flo, fix = La#lf.fix orelse Lb#lf.fix,
	 lit = La#lf.lit andalso Lb#lf.lit }.

rescale(L=#lf{ scale = S }, S) -> L;
rescale(L=#lf{ lin = Lin, scale = S0 }, S) ->
    %% aligned to a fixed point scale it is fixed point from here on
    L#lf{ lin = scale(Lin, 1 bsl (S - S0)), scale = S, fix = true }.

%% {Form, Scale, Bs}: a float literal makes the term fixed point at
%% the common scale, or at the --fixpoint default when nothing else is
finish(#lf{ lin = Lin, fix = false, flo = Flo }, Bs) when Flo == 0.0 ->
    {Lin, 0, Bs};
finish(#lf{ lin = Lin, scale = S0, fix = Fix, flo = Flo }, Bs) ->
    S = case Fix of
	    true -> S0;
	    false -> maps:get(fixpoint, Bs#bs.option, 16)
	end,
    Lin1 = case Fix of
	       true -> Lin;
	       false -> scale(Lin, 1 bsl S)
	   end,
    {Lin1#lin{ const = Lin1#lin.const + round(Flo * (1 bsl S)) }, S, Bs}.

%% the form as a value: one column tree.  A negative coefficient
%% -b*y is b*~y - b, so the tree adds positive terms and a constant
%% C'; when C' is negative the result can be, and it is built in two's
%% complement at the width W of its bounds as the low W bits of the
%% tree with the constant C' mod 2^W.  Scale > 0 makes it fixed point,
%% whose raw integer is signed.
materialize(#lin{ terms = Ts, const = C }, Scale, Bs) when map_size(Ts) =:= 0 ->
    V = case {C < 0, Scale} of
	    {false, 0} -> varp_arith:uconst(C);
	    _ -> varp_arith:iconst(C)
	end,
    {typed(V, Scale), Bs};
materialize(Lin, Scale, Bs) ->
    Key = {Lin, Scale},
    case maps:find(Key, Bs#bs.forms) of
	{ok, V} -> {V, Bs};      %% the same form built once
	error ->
	    {V, Bs1} = materialize_(Lin, Scale, Bs),
	    {V, Bs1#bs{ forms = maps:put(Key, V, Bs1#bs.forms) }}
    end.

%% the low N bits of the form as Ty (uint | int | {fix,F}): wrap
materialize_wrap(Lin, N, Ty, Bs) ->
    Key = {Lin, {wrap, N, Ty}},
    case maps:find(Key, Bs#bs.forms) of
	{ok, V} -> {V, Bs};
	error ->
	    {Terms, Cp, _Umax} = tree_terms(Lin),
	    M = 1 bsl N,
	    K = ((Cp rem M) + M) rem M,
	    Bits0 = varp_circuit:weighted_sum(Bs#bs.vp, Terms, K, N),
	    Bits = Bits0 ++ lists:duplicate(N - length(Bits0), false),
	    V = case Ty of
		    uint -> {uint, N, Bits};
		    int -> {int, N, Bits};
		    {fix,_} -> {Ty, N, Bits}
		end,
	    {V, Bs#bs{ forms = maps:put(Key, V, Bs#bs.forms) }}
    end.

%% the tree's terms (positive weights, a negative coefficient on the
%% negated literal), the constant C' and the largest sum
tree_terms(#lin{ terms = Ts, const = C }) ->
    Terms = [case A > 0 of
		 true -> {A, X};
		 false -> {-A, -X}
	     end || {X, A} <- maps:to_list(Ts)],
    Negative = lists:sum([-A || {_, A} <- maps:to_list(Ts), A < 0]),
    {Terms, C - Negative, lists:sum([A || {A, _} <- Terms])}.

materialize_(#lin{ terms = Ts, const = C }, Scale, Bs) ->
    V = varp_circuit:signed_sum(Bs#bs.vp, [{A, X} || {X, A} <- maps:to_list(Ts)], C),
    V1 = case {V, Scale} of
	     {_, 0} -> V;
	     {{int, _, _}, _} -> typed(V, Scale);
	     {{uint, N, Bits}, _} -> typed({int, N + 1, Bits ++ [false]}, Scale)
	 end,
    {V1, Bs}.

typed(V, 0) -> V;
typed({int, N, Bits}, S) -> {{fix, S}, N, Bits};
typed({uint, N, Bits}, S) -> {{fix, S}, N + 1, Bits ++ [false]}.

%% ------------------------------------------------------------------
%% --ops pb: a comparison of two linear sides as one rule.
%%
%% A op B is A - B op 0: the difference is one form, normalised as a
%% rule (constant to the right, divided by the gcd, decided by the
%% bounds when they decide it), built as one two's complement tree,
%% and the answer is its sign bit (>=) or the zero test of its bits
%% (= and !=).  A side that is not linear (a float754 value) makes it
%% the ordinary comparison of the two values.  Returns {value,
%% {bool,L}, Bs}; the destination X is used by the ordinary path only.
%% ------------------------------------------------------------------
linear_compare(X, Op, A, B, Bs) ->
    {Ra, Bs1} = lt_(A, Bs),
    {Rb, Bs2} = lt_(B, Bs1),
    case {Ra, Rb} of
	{{lf, La}, {lf, Lb}} ->
	    Diff = combine('sub', La, Lb),
	    {Form, S, Bs3} = finish(Diff, Bs2),
	    Rule = constraint(Op, Form, #lin{}),
	    %% the difference as one tree, or the two sides and a
	    %% comparator: whichever the estimate says is smaller.  Two
	    %% plain vectors compare cheaper than they subtract; a side
	    %% with a constant or several terms folds into the difference.
	    case Rule =:= true orelse Rule =:= false orelse nif_rule(Rule, Bs3) orelse
		est_rule(Rule) + width_of(La, Lb, S) div 8 < est_sides(Op, La, Lb, S) of
		true ->
		    {L, Bs4} = rule_literal(Rule, Bs3),
		    {value, {bool, L}, Bs4};
		false ->
		    {value, V, Bs4} = compare_sides(X, Op, La, Lb, S, Bs3),
		    case {Rule, V} of
			{{RelOp, Lin, C}, {bool, L}} -> channel(RelOp, Lin, C, L, Bs4);
			_ -> ok
		    end,
		    {value, V, Bs4}
	    end;
	_ ->
	    {Va, Bs3} = val(Ra, Bs2),
	    {Vb, Bs4} = val(Rb, Bs3),
	    {V, Bs5} = varp_formula:operation2(Op, X, Va, Vb, Bs4),
	    {value, V, Bs5}
    end.

%% the two sides as values at the common scale, compared as usual
%% (varp_arith's comparators; --pb print notes the rule there)
compare_sides(X, Op, La, Lb, S, Bs) ->
    {Fa, _, Bs1} = finish(rescale(La, S), Bs),
    {Fb, _, Bs2} = finish(rescale(Lb, S), Bs1),
    {Va, Bs3} = materialize(Fa, S, Bs2),
    {Vb, Bs4} = materialize(Fb, S, Bs3),
    {V, Bs5} = varp_formula:operation2(Op, X, Va, Vb, Bs4),
    {value, V, Bs5}.

%% cost in full adders: a tree costs its input bits less its width,
%% a comparator about one per bit, an equality half of one
est_rule({RelOp, Lin, C}) ->
    est_tree(Lin#lin{ const = Lin#lin.const - C }) +
	case RelOp of '>=' -> 0; _ -> width(Lin) div 2 end.

%% a comparator against a constant folds to a few gates per bit
est_sides(Op, La, Lb, S) ->
    #lf{ lin = A } = rescale(La, S),
    #lf{ lin = B } = rescale(Lb, S),
    N = width_of(La, Lb, S),
    Const = int_const(La) =/= false orelse int_const(Lb) =/= false,
    est_tree(A) + est_tree(B) +
	case {Op, Const} of
	    {_, true} -> N div 4;
	    {'eq', _} -> N div 2;
	    {'neq', _} -> N div 2;
	    _ -> N
	end.

width_of(La, Lb, S) ->
    #lf{ lin = A } = rescale(La, S),
    #lf{ lin = B } = rescale(Lb, S),
    erlang:max(width(A), width(B)).

est_tree(Lin) ->
    {Terms, Cp, _Umax} = tree_terms(Lin),
    W = width(Lin),
    %% a negative constant goes in as its two's complement, many ones
    M = 1 bsl W,
    K = ((Cp rem M) + M) rem M,
    Inputs = lists:sum([popcount(A) || {A, _} <- Terms]) + popcount(K),
    erlang:max(0, Inputs - W).

width(Lin) ->
    {Lo, Hi} = bounds(Lin),
    erlang:max(varp_math:unsigned_size(erlang:max(Hi, 0)),
	       varp_math:unsigned_size(erlang:max(-Lo, 0))) + 1.

popcount(0) -> 0;
popcount(N) -> (N band 1) + popcount(N bsr 1).

%% the literal of a normalised rule: Sum >= C is the sign of Sum - C
%% being clear, Sum = C is Sum - C being all zero
rule_literal(true, Bs) -> {true, Bs};
rule_literal(false, Bs) -> {false, Bs};
rule_literal(Rule = {RelOp, Lin, C}, Bs) ->
    case nif_rule(Rule, Bs) of
	true -> rule_literal_nif(RelOp, Lin, C, Bs);
	false ->
	    {L, Bs1} = rule_literal_tree(Rule, Bs),
	    channel(RelOp, Lin, C, L, Bs1),
	    {L, Bs1}
    end.

%% --eq channel: the tree's equality literal e also bounds the sum in
%% the solver: e -> sum >= C and e -> sum <= C as the rules sum + (C -
%% lo)*!e >= C and -sum + (hi - C)*!e >= -C.  The tree gives the bits
%% and the other direction (!e -> sum != C); the rules give the bounds
%% the tree cannot see (Y == 3*X && Y < 10 bounds X at once).
channel(RelOp, Lin = #lin{ terms = Ts, const = K }, C, L, Bs)
  when RelOp =:= '='; RelOp =:= '!=' ->
    case maps:get(eq, Bs#bs.option, rule) =:= channel andalso
	maps:get(rules, Bs#bs.option, true) andalso fits_rule(Lin, C) of
	true ->
	    E = case RelOp of '=' -> L; '!=' -> neg_lit(L) end,
	    case E of
		false -> ok;
		_ ->
		    Terms = [{A, V} || {V, A} <- maps:to_list(Ts)],
		    eq_rules(Terms, C - K, E, Bs#bs.vp)
	    end;
	false -> ok
    end;
channel(_, _, _, _, _) ->
    ok.

eq_rules(Terms, C, E, Vp) ->
    Lo = lists:sum([min(A, 0) || {A, _} <- Terms]),
    Hi = lists:sum([max(A, 0) || {A, _} <- Terms]),
    Guard = case E of true -> []; _ -> [{C - Lo, -E}] end,
    rule(Vp, Terms ++ Guard, C),
    Guard2 = case E of true -> []; _ -> [{Hi - C, -E}] end,
    rule(Vp, [{-A, V} || {A, V} <- Terms] ++ Guard2, -C).

%% --rules (default under --ops pb): a >= comparison the solver can
%% take is a rule there (varp_nif:add_rule), an equality or != one
%% under --eq rule (varp_nif:add_eq_rule); a sum too wide is not
nif_rule({RelOp, Lin, C}, Bs) ->
    maps:get(rules, Bs#bs.option, true) andalso fits_rule(Lin, C) andalso
	(RelOp =:= '>=' orelse maps:get(eq, Bs#bs.option, rule) =:= rule).

%% what the solver's rule takes: coefficients and the bound within 2^62
%% and their sum below 2^63; a wider sum goes to the sign tree
fits_rule(#lin{ terms = Ts, const = K }, C) ->
    Lim = 1 bsl 62,
    abs(C - K) =< Lim andalso
	lists:all(fun(A) -> abs(A) =< Lim end, maps:values(Ts)) andalso
	lists:sum([abs(A) || A <- maps:values(Ts)]) + abs(C - K) < 2 * Lim.

%% b <-> sum >= C as two rules, b weighted to let the other side go:
%% sum + (C - lo)*!b >= C holds whatever the sum when b is false, and
%% -sum + (hi - C + 1)*b >= 1 - C (sum <= C - 1) holds whatever it is
%% when b is true; lo and hi are the least and the most the sum can be.
%% A rule whose literals cannot satisfy it, or that the values violate,
%% is a contradiction, as a clause is.
%%
%% An equality is NOT two >= rules: over the bits of a number they
%% propagate next to nothing until most bits are decided (X == 1000.0
%% at 32 bits ran 750k conflicts under backtracking without finding
%% the one model), where the tree's bits are facts at once.  It is one
%% equality rule with the column propagator (--eq rule), or the column
%% tree (--eq tree), or the tree and two bounding rules (--eq channel).
rule_literal_nif('>=', #lin{ terms = Ts, const = K }, C, Bs) ->
    {ge_literal([{A, V} || {V, A} <- maps:to_list(Ts)], C - K, Bs), Bs};
rule_literal_nif('=', #lin{ terms = Ts, const = K }, C, Bs) ->
    {eq_literal([{A, V} || {V, A} <- maps:to_list(Ts)], C - K, Bs), Bs};
rule_literal_nif('!=', Lin, C, Bs) ->
    {L, Bs1} = rule_literal_nif('=', Lin, C, Bs),
    {neg_lit(L), Bs1}.

ge_literal(Terms, C, Bs) ->
    Lo = lists:sum([min(A, 0) || {A, _} <- Terms]),
    Hi = lists:sum([max(A, 0) || {A, _} <- Terms]),
    if C =< Lo -> true;
       C > Hi -> false;
       true ->
	    Vp = Bs#bs.vp,
	    B = varp_circuit:var(Vp),
	    rule(Vp, Terms ++ [{C - Lo, -B}], C),
	    rule(Vp, [{-A, V} || {A, V} <- Terms] ++ [{Hi - C + 1, B}], 1 - C),
	    B
    end.

%% b <-> sum = C as one equality rule with b its guard
%% (varp_nif:add_eq_rule, the column propagator of doc/PB.md)
eq_literal(Terms, C, Bs) ->
    Lo = lists:sum([min(A, 0) || {A, _} <- Terms]),
    Hi = lists:sum([max(A, 0) || {A, _} <- Terms]),
    if C < Lo; C > Hi -> false;
       true ->
	    Vp = Bs#bs.vp,
	    B = varp_circuit:var(Vp),
	    case varp_nif:add_eq_rule(Vp, Terms, C, B) of
		{false, _} -> throw(contradiction);
		_ -> B
	    end
    end.

rule(Vp, Terms, C) ->
    case varp_nif:add_rule(Vp, Terms, C) of
	false -> throw(contradiction);
	{false, _} -> throw(contradiction);
	_ -> ok
    end.

%% ------------------------------------------------------------------
%% Assertions over literal terms, [{A, Lit}] with Lit a literal or
%% true/false: the OPB reader's constraints and the bound a PBO search
%% puts on its objective between models (varp_opb).  The sum Op C is
%% a plain rule in the solver when it takes one (no guard, as a fact),
%% else the comparison's tree with its literal a fact.  Throws
%% contradiction when it cannot hold.
%% ------------------------------------------------------------------
assert(Op, Terms, C, Bs) ->
    assert_rule(rule_of(Op, lin_of_terms(Terms), C), Bs).

%% a cardinality constraint over literals, b <-> (number true) Op K,
%% reified the way a comparison is (a rule in the solver, or its tree):
%% the quantifier forms [EQ K], [GT K] ... under --ops pb
cardinality(Op, Lits, K, Bs) ->
    rule_literal(rule_of(Op, lin_of_terms([{1, L} || L <- Lits]), K), Bs).

%% Lin Op C as the normalised constraint {RelOp, Lin', C'} | true | false
rule_of(Op, Lin, C) ->
    case Op of
	'>=' -> normalize({'>=', shift(Lin, -C)});
	'>'  -> normalize({'>=', shift(Lin, -C - 1)});
	'<=' -> normalize({'>=', shift(neg(Lin), C)});
	'<'  -> normalize({'>=', shift(neg(Lin), C - 1)});
	'='  -> normalize({'=', shift(Lin, -C)});
	'!=' -> normalize({'!=', shift(Lin, -C)})
    end.

shift(L, K) -> L#lin{ const = L#lin.const + K }.

assert_rule(true, Bs) -> Bs;
assert_rule(false, _Bs) -> throw(contradiction);
assert_rule(Rule = {RelOp, Lin = #lin{ terms = Ts, const = K }, C}, Bs) ->
    Vp = Bs#bs.vp,
    case nif_rule(Rule, Bs) of
	true ->
	    Terms = [{A, V} || {V, A} <- maps:to_list(Ts)],
	    case RelOp of
		'>=' -> rule(Vp, Terms, C - K);
		'=' ->
		    case varp_nif:add_eq_rule(Vp, Terms, C - K, true) of
			false -> throw(contradiction);
			{false, _} -> throw(contradiction);
			_ -> ok
		    end;
		'!=' ->
		    {L, _} = rule_literal_nif('=', Lin, C, Bs),
		    fact(Vp, neg_lit(L))
	    end,
	    Bs;
	false ->
	    {L, Bs1} = rule_literal_tree(Rule, Bs),
	    channel(RelOp, Lin, C, L, Bs1),
	    fact(Vp, L),
	    Bs1
    end.

fact(_Vp, true) -> ok;
fact(_Vp, false) -> throw(contradiction);
fact(Vp, L) -> varp_circuit:clause(Vp, [L]).

%% the linear form of literal terms, a negated literal as W - W*x
lin_of_terms(Terms) ->
    lists:foldl(fun({A, X}, L) -> term(L, X, A) end, #lin{}, Terms).

%% the sum's value where the solver stands (every literal decided)
value_of_terms(Terms, Vp) ->
    lists:sum([A || {A, X} <- Terms, lit_value(Vp, X)]).

lit_value(_Vp, true) -> true;
lit_value(_Vp, false) -> false;
lit_value(Vp, X) ->
    case varp_nif:value(Vp, X) of
	true -> true;
	false -> false;
	undefined -> error({undecided, X})
    end.

%% the comparison as a sign tree: the difference built as a column
%% tree (materialize) and its sign bit, or none/any of its bits
rule_literal_tree({RelOp, Lin, C}, Bs) ->
    {V, Bs1} = materialize(Lin#lin{ const = Lin#lin.const - C }, 0, Bs),
    Vp = Bs1#bs.vp,
    L = case {RelOp, V} of
	    {'>=', {uint, _, _}} -> true;             %% never negative
	    {'>=', {int, _, Bits}} -> neg_lit(lists:last(Bits));
	    {'=', {_, _, Bits}} -> varp_circuit:none(Vp, Bits);
	    {'!=', {_, _, Bits}} -> varp_circuit:any(Vp, Bits)
	end,
    {L, Bs1}.

neg_lit(true) -> false;
neg_lit(false) -> true;
neg_lit(L) -> -L.
