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

-export([enabled/1]).
-export([note1/4, note2/5, note_wrap/3, note_ite/5, note_shift/4]).
-export([of_value/2, from_bits/2, add/2, sub/2, neg/1, scale/2]).
-export([constraint/3, normalize/1, bounds/1, format/3]).
-export([linear_term/2, linear_term/3, linear_compare/5, materialize/3]).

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

enabled(Bs) ->
    maps:get(pb, Bs#bs.option, off) =/= off.

%% ------------------------------------------------------------------
%% Hooks: called with the result of an operation, return the result
%% ------------------------------------------------------------------

%% unary: neg notes a form, '=' (assignment to X) prints an equality
note1(Op, X, A, {R, Bs}) ->
    case enabled(Bs) of
	false -> {R, Bs};
	true -> note1_(Op, X, A, R, Bs)
    end.

%% a fixed point or float literal operand: the fix layer redoes the
%% operation on the raw integers, which is where it is noted once
note1_(_Op, X, A, R, Bs) when ?is_special(A); ?is_special(X) ->
    {R, Bs};
note1_('neg', undefined, A, R, Bs) ->
    store(R, neg(of_value(A, Bs)), Bs);
note1_('neg', X, A, R, Bs) when is_tuple(X) ->
    emit('=', fact, of_value(X, Bs), neg(of_value(A, Bs)), R, Bs);
note1_('=', X, A, R, Bs) when is_tuple(X) ->
    emit('=', fact, of_value(X, Bs), of_value(A, Bs), R, Bs);
note1_(_Op, _X, _A, R, Bs) ->
    {R, Bs}.

%% binary: + - *const <<const note a form (no destination) or print
%% X = A op B (destination); a comparison prints its rule, reified
%% by the result literal
note2(Op, X, A, B, {R, Bs}) ->
    case enabled(Bs) of
	false -> {R, Bs};
	true -> note2_(Op, X, A, B, R, Bs)
    end.

note2_(_Op, X, A, B, R, Bs) when ?is_special(A); ?is_special(B); ?is_special(X) ->
    {R, Bs};
note2_(Op, X, A, B, R, Bs) ->
    La = atomize(Op, A, of_value(A, Bs), Bs),
    Lb = atomize(Op, B, of_value(B, Bs), Bs),
    case linear_op(Op, La, Lb, A, B) of
	false when Op =:= 'lt'; Op =:= 'lte'; Op =:= 'gt'; Op =:= 'gte';
		   Op =:= 'eq'; Op =:= 'neq'; Op =:= '=' ->
	    case R of
		{bool, Rl} -> emit(Op, Rl, La, Lb, R, Bs);
		_ -> {R, Bs}
	    end;
	false when Op =:= 'mul'; Op =:= 'div'; Op =:= 'rem';
		   Op =:= 'min'; Op =:= 'max' ->
	    %% not linear: the result is an atom, say what defines it
	    define(R, nonlinear(Op, La, Lb, Bs), Bs);
	false ->
	    {R, Bs};
	L when X =:= undefined ->
	    store(R, L, Bs);
	L ->
	    emit('=', fact, of_value(X, Bs), L, R, Bs)
    end.

%% a wrapped value (E mod 2^n) inside further arithmetic is an atom:
%% its definition is printed and its own bits go into the sum.  In a
%% comparison it stays, and prints inline as Y = (E) mod 2^n.
atomize(Op, V, L=#lin{ mod = M }, Bs)
  when M =/= undefined, (Op =:= 'add' orelse Op =:= 'sub' orelse
			 Op =:= 'mul' orelse Op =:= 'shl') ->
    define(V, expr(L, Bs), Bs),
    trivial(key(V));
atomize(_Op, _V, L, _Bs) ->
    L.

linear_op(_Op, false, _Lb, _A, _B) -> false;
linear_op(_Op, _La, false, _A, _B) -> false;
linear_op('add', La, Lb, _A, _B) -> add(La, Lb);
linear_op('sub', La, Lb, _A, _B) -> sub(La, Lb);
linear_op('mul', La, Lb, _A, _B) ->
    case {constant(La), constant(Lb)} of
	{K, _} when is_integer(K) -> scale(Lb, K);
	{_, K} when is_integer(K) -> scale(La, K);
	_ -> false
    end;
linear_op('shl', La, Lb, _A, _B) ->
    case constant(Lb) of
	K when is_integer(K), K >= 0 -> scale(La, 1 bsl K);
	_ -> false
    end;
linear_op(_Op, _La, _Lb, _A, _B) -> false.

nonlinear(Op, La, Lb, Bs) when Op =:= 'min'; Op =:= 'max' ->
    [atom_to_list(Op), "(", expr(La, Bs), ", ", expr(Lb, Bs), ")"];
nonlinear(Op, La, Lb, Bs) ->
    Sym = case Op of 'mul' -> " * "; 'div' -> " / "; 'rem' -> " % " end,
    case {Op, constant(Lb)} of
	{'div', K} when is_integer(K), K > 0 ->
	    ["(", expr(La, Bs), ") / ", integer_to_list(K),
	     "   [", expr(La, Bs), " = ", integer_to_list(K), "*q + r, 0 <= r < ",
	     integer_to_list(K), "]"];
	{'rem', K} when is_integer(K), K > 0 ->
	    ["(", expr(La, Bs), ") % ", integer_to_list(K),
	     "   [", expr(La, Bs), " = ", integer_to_list(K), "*q + r, 0 <= r < ",
	     integer_to_list(K), "]"];
	_ ->
	    ["(", expr(La, Bs), ")", Sym, "(", expr(Lb, Bs), ")"]
    end.

%% a mux over vectors: the result R is T under C and E under not C,
%% two guarded rules
note_ite(C, R, T, E, Bs) ->
    case enabled(Bs) andalso of_value(R, Bs) =/= false andalso
	of_value(T, Bs) =/= false andalso of_value(E, Bs) =/= false of
	false -> ok;
	true ->
	    Lr = of_value(R, Bs),
	    guarded(C, Lr, of_value(T, Bs), Bs),
	    guarded(-C, Lr, of_value(E, Bs), Bs)
    end,
    Bs.

%% G -> R = V as the normalised rule; a wrapped V prints as (V) mod M
guarded(G, Lr, Lv=#lin{ mod = undefined }, Bs) ->
    io:format("pb: ~s -> ~s\n", [literal(G, Bs), format(constraint('=', Lr, Lv), fact, Bs)]);
guarded(G, Lr, Lv, Bs) ->
    io:format("pb: ~s -> ~s\n", [literal(G, Bs), format_mod(Lr, Lv, Lv#lin.mod, fact, Bs)]).

%% R is V shifted down K bits (floor of V / 2^K): an atom, defined
note_shift(R, V, K, Bs) ->
    case enabled(Bs) andalso of_value(V, Bs) of
	false -> Bs;
	L ->
	    case constant(of_value(R, Bs)) of
		false ->
		    element(2, define(R, ["(", expr(L, Bs), ") >> ", integer_to_list(K)], Bs));
		_ -> Bs
	    end
    end.

%% the definition of an atom: its own bits on the left.  A result
%% that is a slice of named vectors (X[2..31] is X >> 2) needs none.
define(R, Text, Bs) ->
    case trivial(key(R)) of
	false -> ok;
	Lr ->
	    case constant(Lr) =:= false andalso anonymous(Lr, Bs) of
		true -> io:format("pb: ~s := ~s\n", [expr(Lr, Bs), Text]);
		false -> ok
	    end
    end,
    {R, Bs}.

anonymous(#lin{ terms = Ts }, Bs) ->
    lists:any(fun(V) -> varp_nif:get_symbol(Bs#bs.vp, V) =:= [] end,
	      maps:keys(Ts)).

%% wrap(E, T): the result V is E modulo 2^N when E has a form
note_wrap(V, E, Bs) ->
    case enabled(Bs) andalso is_tuple(V) andalso is_tuple(E) of
	false -> Bs;
	true ->
	    case {V, of_value(E, Bs)} of
		{_, false} -> Bs;
		{{T,N,_}, L=#lin{ mod = undefined }}
		  when ?is_int_type(T); element(1, T) =:= fix ->
		    element(2, store(V, L#lin{ mod = 1 bsl N }, Bs));
		_ -> Bs
	    end
    end.

store(R, false, Bs) ->
    {R, Bs};
store(R, L, Bs) when is_tuple(R) ->
    {R, Bs#bs{ linear = maps:put(key(R), L, Bs#bs.linear) }};
store(R, _L, Bs) ->
    {R, Bs}.

%% ------------------------------------------------------------------
%% Forms
%% ------------------------------------------------------------------

%% the form of a built value: a noted one, or the bits themselves.
%% A fixed point value is its raw bits as a signed integer, the key
%% the fix layer's raw operations were noted under.
of_value(V, Bs) when is_tuple(V) ->
    K = key(V),
    case maps:find(K, Bs#bs.linear) of
	{ok, L} -> L;
	error -> trivial(K)
    end;
of_value(_, _Bs) ->
    false.

key({{fix,_}, N, Xs}) -> {int, N, Xs};
key(V) -> V.

trivial({bool, X}) -> from_bits([X], false);
trivial({uint, _, Xs}) -> from_bits(Xs, false);
trivial({bit, _, Xs}) -> from_bits(Xs, false);
trivial({int, _, Xs}) -> from_bits(Xs, true);
trivial(_) -> false.     %% fixpoint and float: their layers hand us raw ints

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

constant(#lin{ terms = Ts, const = C, mod = undefined }) when map_size(Ts) =:= 0 -> C;
constant(_) -> false.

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
%% Printing
%% ------------------------------------------------------------------

%% emit the rule of Op between the forms La and Lb, reified by Reif
%% (a literal, or fact for an assertion), and pass the result through
emit(_Op, _Reif, false, _Lb, R, Bs) -> {R, Bs};
emit(_Op, _Reif, _La, false, R, Bs) -> {R, Bs};
emit(Op, Reif, La, Lb, R, Bs) ->
    Line = case {Op, La#lin.mod, Lb#lin.mod} of
	       {_, undefined, undefined} ->
		   case {Reif, constraint(Op, La, Lb)} of
		       %% a comparison of constants folded at build time,
		       %% isnan(0.1): nothing a backend would get
		       {B, C} when is_boolean(B), is_boolean(C) -> false;
		       {_, C} -> format(C, Reif, Bs)
		   end;
	       {E, undefined, M} when E =:= '='; E =:= 'eq' ->
		   format_mod(La, Lb, M, Reif, Bs);
	       {E, M, undefined} when E =:= '='; E =:= 'eq' ->
		   format_mod(Lb, La, M, Reif, Bs);
	       _ ->
		   false
	   end,
    case Line of
	false -> ok;
	_ ->
	    io:format("pb: ~s\n", [Line]),
	    case maps:get(pb, Bs#bs.option, off) of
		guard when La#lin.mod =:= undefined, Lb#lin.mod =:= undefined ->
		    [io:format("pb:   ~s\n", [G])
		     || G <- guards(constraint(Op, La, Lb), Reif, Bs)];
		_ -> ok
	    end
    end,
    {R, Bs}.

%% --pb guard: the reified rule as the guarded rules a backend would
%% lay down, with the big M from the bounds of the sum.  b -> S >= C
%% is S + M*!b >= C with M = C - min(S); the other direction of an
%% equality is a disjunction and needs a split literal, which is said.
guards({'>=', L, C}, B, Bs) when is_integer(B) ->
    {Lo, Hi} = bounds(L),
    [[sum(L, Bs), " + ", integer_to_list(C - Lo), "*", literal(-B, Bs),
      " >= ", integer_to_list(C)],
     [sum(neg(L), Bs), " + ", integer_to_list(Hi - C + 1), "*", literal(B, Bs),
      " >= ", integer_to_list(1 - C)]];
guards({'=', L, C}, B, Bs) when is_integer(B) ->
    {Lo, Hi} = bounds(L),
    [[sum(L, Bs), " + ", integer_to_list(C - Lo), "*", literal(-B, Bs),
      " >= ", integer_to_list(C)],
     [sum(neg(L), Bs), " + ", integer_to_list(Hi - C), "*", literal(-B, Bs),
      " >= ", integer_to_list(-C)],
     [literal(-B, Bs), " -> ", sum(L, Bs), " != ", integer_to_list(C),
      "  (split literal d: d -> >= ", integer_to_list(C + 1),
      ", !d -> <= ", integer_to_list(C - 1), ")"]];
guards({'!=', L, C}, B, Bs) when is_integer(B) ->
    guards({'=', L, C}, -B, Bs);
guards(_, _, _) ->
    [].

format(false, Reif, Bs) -> [reif(Reif, Bs), "false"];
format(true, Reif, Bs) -> [reif(Reif, Bs), "true"];
format({Op, L, C}, Reif, Bs) ->
    [reif(Reif, Bs), sum(L, Bs), " ", atom_to_list(Op), " ", integer_to_list(C)].

format_mod(Plain, Wrapped, M, Reif, Bs) ->
    [reif(Reif, Bs), sum(Plain, Bs), " = (", sum(Wrapped, Bs), ") mod ",
     integer_to_list(M)].

reif(fact, _Bs) -> "";
reif(true, _Bs) -> "true <-> ";
reif(false, _Bs) -> "false <-> ";
reif(L, Bs) -> [literal(L, Bs), " <-> "].

literal(L, Bs) when L < 0 -> [$!|literal(-L, Bs)];
literal(L, Bs) ->
    case varp_nif:get_symbol(Bs#bs.vp, L) of
	[{{Name,Args},bool,1,0}] -> varp_format:format_internal_symbol({Name,Args});
	_ -> [$v|integer_to_list(L)]
    end.

%% a form as text, with its modulus when it has one
expr(L=#lin{ mod = undefined }, Bs) -> sum(L, Bs);
expr(L=#lin{ mod = M }, Bs) -> ["(", sum(L, Bs), ") mod ", integer_to_list(M)].

%% the sum as text: terms grouped by symbol, a whole vector with the
%% weights 2^i as its name, a run of anonymous variables with those
%% weights as v12..v43, anything else bit by bit
sum(#lin{ terms = Ts, const = K }, Bs) ->
    Groups = group(maps:to_list(Ts), Bs),
    Items = lists:append([item(G) || G <- Groups]) ++ [{K, ""} || K =/= 0],
    case Items of
	[] -> "0";
	_ -> terms(Items)
    end.

terms([{A, Name}|Items]) ->
    [first_term(A, Name) | [next_term(B, N) || {B, N} <- Items]].

first_term(A, "") -> integer_to_list(A);
first_term(1, Name) -> Name;
first_term(-1, Name) -> [$-|Name];
first_term(A, Name) when A < 0 -> ["-", integer_to_list(-A), "*", Name];
first_term(A, Name) -> [integer_to_list(A), "*", Name].

next_term(A, "") when A < 0 -> [" - ", integer_to_list(-A)];
next_term(A, "") -> [" + ", integer_to_list(A)];
next_term(1, Name) -> [" + ", Name];
next_term(-1, Name) -> [" - ", Name];
next_term(A, Name) when A < 0 -> [" - ", integer_to_list(-A), "*", Name];
next_term(A, Name) -> [" + ", integer_to_list(A), "*", Name].

%% [{Key, [{Pos, Var, Coef}]}], Key = {sym, Name, Args, Type, Len} | anon
group(Terms, Bs) ->
    Vp = Bs#bs.vp,
    Tagged = [case varp_nif:get_symbol(Vp, V) of
		  [{{Name,Args},Type,Len,Pos}] ->
		      {{sym,Name,Args,Type,Len}, {Pos, V, W}};
		  _ ->
		      {anon, {V, V, W}}
	      end || {V, W} <- Terms],
    Keys = lists:usort([Key || {Key, _} <- Tagged]),
    [{Key, lists:sort([T || {K, T} <- Tagged, K =:= Key])} || Key <- Keys].

%% one group to a list of {Coef, Name} items (a vector gives one item)
item({{sym,Name,Args,Type,Len}, Bits}) ->
    SName = lists:flatten(varp_format:format_internal_symbol({Name,Args})),
    case vector_coef(Bits, Type, Len) of
	{A, whole} -> [{A, SName}];
	{A, Lo, Hi} -> [{A, [SName, "[", integer_to_list(Lo), "..",
			     integer_to_list(Hi), "]"]}];
	false -> bits(Bits, fun(Pos) -> [SName, "[", integer_to_list(Pos), "]"] end)
    end;
item({anon, Bits}) ->
    [case Run of
	 {A, V, V, _S} -> {A, [$v|integer_to_list(V)]};
	 {A, V1, V2, 1} -> {A, ["v", integer_to_list(V1), "..v", integer_to_list(V2)]};
	 {A, V1, V2, S} -> {A, ["v", integer_to_list(V1), "..v", integer_to_list(V2),
				":", integer_to_list(S)]}
     end || Run <- runs(Bits)].

%% one item per bit
bits(Bits, Name) ->
    [{W, Name(Pos)} || {Pos, _V, W} <- Bits].

%% the bits Lo..Hi of a vector with weights A*2^(Pos-Lo) (the sign bit
%% of an int negative) is A times the vector, or A times a slice of it:
%% X[2..31] is X >> 2
vector_coef([{Lo, _, A}|_] = Bits, Type, Len) ->
    Signed = signed_type(Type),
    case lists:all(fun({Pos, _, W}) ->
			   W =:= weight(A, Pos - Lo, Signed andalso Pos =:= Len-1)
		   end, Bits) andalso contiguous(Bits, Lo) of
	true when Lo =:= 0, length(Bits) =:= Len -> {A, whole};
	true -> {A, Lo, Lo + length(Bits) - 1};
	false -> false
    end.

%% int, and fixF: a fixed point vector is a signed raw integer
signed_type(int) -> true;
signed_type(T) when is_atom(T) ->
    case atom_to_list(T) of
	"fix" ++ _ -> true;
	_ -> false
    end.

weight(A, Pos, true) -> -(A bsl Pos);
weight(A, Pos, false) -> A bsl Pos.

contiguous([{Pos, _, _}|Bits], Pos) -> contiguous(Bits, Pos+1);
contiguous([], _) -> true;
contiguous(_, _) -> false.

%% anonymous variables: ids V0, V0+S, V0+2S .. with weights A*2^i
%% (a mux or a signed quotient allocates its bits with a stride)
runs([{_, V, A}|Bits]) -> runs(Bits, V, A, V, 1, undefined, []).

runs([{_, V, W}|Bits], V0, A, Last, I, S, Acc)
  when W =:= A bsl I, V > Last, (S =:= undefined orelse V =:= Last + S) ->
    runs(Bits, V0, A, V, I+1, V - Last, Acc);
runs([{_, V, W}|Bits], V0, A, Last, _I, S, Acc) ->
    runs(Bits, V, W, V, 1, undefined, [{A, V0, Last, stride(S)}|Acc]);
runs([], V0, A, Last, _I, S, Acc) ->
    lists:reverse([{A, V0, Last, stride(S)}|Acc]).

stride(undefined) -> 1;
stride(S) -> S.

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
	    Bs1 = case enabled(Bs) of
		      true -> element(2, store(V, Lin#lin{ mod = M }, Bs));
		      false -> Bs
		  end,
	    {V, Bs1#bs{ forms = maps:put(Key, V, Bs1#bs.forms) }}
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

materialize_(Lin=#lin{ terms = Ts, const = C }, Scale, Bs) ->
    V = varp_circuit:signed_sum(Bs#bs.vp, [{A, X} || {X, A} <- maps:to_list(Ts)], C),
    V1 = case {V, Scale} of
	     {_, 0} -> V;
	     {{int, _, _}, _} -> typed(V, Scale);
	     {{uint, N, Bits}, _} -> typed({int, N + 1, Bits ++ [false]}, Scale)
	 end,
    %% --pb print sees the form behind the bits
    case enabled(Bs) of
	true -> store(V1, Lin, Bs);
	false -> {V1, Bs}
    end.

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
		    case enabled(Bs4) of
			true -> io:format("pb: ~s\n", [format(Rule, L, Bs4)]);
			false -> ok
		    end,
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
