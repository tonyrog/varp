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

-include("varp.hrl").

%% terms: variable (positive) => coefficient; const: the constant
%% term; mod: the value is the sum modulo 2^k (wrap), printing only
-record(lin, { terms = #{} :: #{pos_integer() => integer()},
	       const = 0 :: integer(),
	       mod :: undefined | pos_integer() }).

-define(is_int_type(T), ((T) =:= uint orelse (T) =:= int orelse
			 (T) =:= bit orelse (T) =:= bool)).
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
