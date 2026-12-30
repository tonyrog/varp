%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2026, Tony Rogvall
%%% @doc
%%%    Craig interpolants out of the replayed proof log, for bmc
%%%    --interpolate (varp_bmc:interpolation/10).
%%%
%%%    A query is the unrolling of one bound split in two: A, the
%%%    states R(0) and the transition into step 1, and B, the
%%%    transitions 2..k with the property failing in some step 1..k.
%%%    The two share the state (and input) of step 1 only: every gate
%%%    of a step is its own.  When the search refutes A and B, the
%%%    replay (varp_proof) gives the derivation of every learnt clause
%%%    as a chain of antecedents, and McMillan's labelling turns the
%%%    chains into an interpolant: an original clause of A contributes
%%%    its literals over the variables B knows, one of B contributes
%%%    true, and a resolution step joins the two sides with "or" when
%%%    the pivot is A's own and with "and" when B knows it.  The
%%%    interpolant of the empty clause is a formula over the shared
%%%    variables with A => I and I, B unsatisfiable: the states one
%%%    step from R, over-approximated, from which the violation is
%%%    out of reach within the bound.
%%%
%%%    The facts of the build (bound at level 0 before the search) are
%%%    part of the derivation too: a fact with a reason clause is a
%%%    unit derived from it and the facts of its other literals, a
%%%    fact bound directly belongs to the side that bound it.  A
%%%    clause the replay folded at level 0 is its raw clause resolved
%%%    with those facts.
%%%
%%%    The interpolant is kept by symbol, not by variable number: a
%%%    leaf is a bit of a state or input at step 1, shifted to step 0,
%%%    so it can be built into the next query's instance (and into
%%%    the fixpoint check) as a circuit over the same names.
%%% @end

-module(varp_interpolate).

-export([query/7, implies/6, size/1, certificate/4]).

-include("varp.hrl").

%% the states R: the initial states and the images taken so far
-type disjunct() :: init | {itp, dag()}.
%% a dag: the root and the nodes, a node an and/or over references;
%% a leaf a bit of a symbol, shifted to step 0
%% a leaf: the polarity, the symbol's name and arguments, the bit,
%% and the width (0 for a boolean)
-type ref() :: boolean() | {lit, boolean(), {binary(), [integer()], integer(), integer()}}
	     | {node, integer()}.
-type dag() :: {ref(), #{ integer() => {'and' | 'or', [ref()]} }}.

%% ------------------------------------------------------------------
%% The query of one bound: A and B built apart, the search, the
%% interpolant.  {sat, Acc, Bs} with the models, {unsat, Dag}, {error,
%% Reason}, or {Res, Acc, Bs} for a timeout, a cancel or an error of
%% the search.
%% ------------------------------------------------------------------

-spec query(map(), atom(), integer(), [disjunct()], list(), list(), map()) ->
	  {sat, list(), #bs{}} | {unsat, dag()} | {error, term()} | {term(), term(), term()}.
query(Info, Kind, K, R, As, Do, GOpts) ->
    Bs0 = varp_formula:new(GOpts#{ proof_output => memory }),
    P = Bs0#bs.proof_fd,
    try
	query_(Info, Kind, K, R, As, Do, GOpts, Bs0)
    catch
	throw:{interpolate, Reason} -> {error, Reason}
    after
	varp_proof:close(P)
    end.

query_(Info, Kind, K, R, As, Do, GOpts, Bs0) ->
    Bs1 = varp_formula:build_assignment_defs(As, Bs0),
    Vp = Bs1#bs.vp,
    P = Bs1#bs.proof_fd,
    %% A: the states and the first transition.  A build that throws
    %% contradiction has found its side false
    {RL, NL, Bs3} =
	try
	    {RL0, Bs2} = build_states(R, Info, Bs1),
	    {{bool, NL0}, Bs2a} = varp_formula:build(varp_system:next_formula(Info, 1), Bs2),
	    {RL0, NL0, Bs2a}
	catch
	    throw:contradiction -> {false, false, Bs1}
	end,
    ACixs = maps:from_list([{C, true} || C <- set_clauses(Vp, ?DELTA)]),
    AFacts = bound_vars(Vp),
    %% no subterm of A is reused by B: the two share the state of step
    %% 1 and nothing else
    Bs4 = Bs3#bs{ share = #{}, forms = #{} },
    %% B: the rest of the path and the violation
    {BL, Bs5} =
	try varp_formula:build(violation(Info, Kind, K), Bs4) of
	    {{bool, BL0}, Bs4a} -> {BL0, Bs4a}
	catch
	    throw:contradiction -> {false, Bs4}
	end,
    BFacts = maps:without(maps:keys(AFacts), bound_vars(Vp)),
    varp_nif:rule_count(Vp) =:= 0 orelse throw({interpolate, rules}),
    Part = #{ a => ACixs,
	      afacts => with_lits(AFacts, [RL, NL]),
	      bfacts => with_lits(BFacts, [BL]) },
    if RL =:= false; NL =:= false ->
	    {unsat, {false, #{}}};
       BL =:= false ->
	    {unsat, {true, #{}}};
       true ->
	    case bind_lits(Vp, [RL, NL, BL]) of
		{false, L} ->
		    %% a side is false under the facts of the other
		    {unsat, to_symbols(conflict(Vp, Part, L), Vp, GOpts)};
		true ->
		    case varp_nif:bcp(Vp) of
			false ->
			    {unsat, to_symbols(conflict(Vp, Part, undefined), Vp, GOpts)};
			true ->
			    search(P, Vp, Part, Do, GOpts, Bs5)
		    end
	    end
    end.

search(P, Vp, Part, Do, GOpts, Bs) ->
    Bs1 = varp:set_global_timeout(Bs#bs{ main = true },
				  maps:get(timeout, GOpts, infinity)),
    varp_proof:clone(P, Vp),
    {Res, Acc, Bs2} = varp:do(Do, [], Bs1),
    case Res of
	_ when Res =:= ?INCONSISTENT; Res =:= ?DONE; Res =:= ?CONTINUE ->
	    case models(Acc) of
		[] ->
		    Summary = varp_proof:replay(P, Bs2),
		    case Summary of
			#{ refuted := true, failed := [], replayed := true } ->
			    N = varp_proof:refuted_step(P),
			    Dag = interpolant(P, Vp, Part, N),
			    {unsat, to_symbols(Dag, Vp, GOpts)};
			_ ->
			    {error, {replay, lists:flatten(varp_proof:format_summary(Summary))}}
		    end;
		_ ->
		    {sat, Acc, Bs2}
	    end;
	_ ->
	    {Res, Acc, Bs2}
    end.

models(Acc) when is_list(Acc) -> Acc;
models(_) -> [].

%% the states R(0): the initial states, or those and the images
build_states(R, Info, Bs) ->
    {Lits, Bs1} =
	lists:mapfoldl(
	  fun(init, B) ->
		  {{bool, L}, B1} = varp_formula:build(varp_system:init_formula(Info), B),
		  {L, B1};
	     ({itp, Dag}, B) ->
		  build_dag(Dag, B)
	  end, Bs, R),
    {varp_circuit:any(Bs1#bs.vp, Lits), Bs1}.

%% the transitions 2..K and the property failing in some step 1..K
violation(Info = #{ props := Props }, Kind, K) ->
    {Kind, P0} = lists:keyfind(Kind, 1, Props),
    P = case Kind of
	    invariant -> P0;
	    reach -> {lop,'not',P0}
	end,
    varp_system:conj(
      [varp_system:next_formula(Info, S) || S <- lists:seq(2, K)] ++
      [varp_system:disj([{lop,'not',varp_system:at(P, {const,S})}
			 || S <- lists:seq(1, K)])]).

set_clauses(Vp, Set) ->
    set_clauses_(Vp, varp_nif:clauseset_first(Vp, Set), []).
set_clauses_(_Vp, false, Acc) -> Acc;
set_clauses_(Vp, Cix, Acc) ->
    set_clauses_(Vp, varp_nif:clauseset_next(Vp, Cix), [Cix|Acc]).

%% the variables bound now (by the build, at level 0)
bound_vars(Vp) ->
    N = varp:get_number_of_variables(Vp),
    maps:from_list([{V, true} || V <- lists:seq(1, N),
				 varp_nif:value(Vp, V) =/= undefined]).

with_lits(Facts, Lits) ->
    lists:foldl(fun(L, M) when is_integer(L) -> M#{ abs(L) => true };
		   (_, M) -> M
		end, Facts, Lits).

%% bind the literals in turn; {false, L} names the one that fell
bind_lits(Vp, [L|Ls]) when is_integer(L) ->
    case varp_nif:bind(Vp, L) of
	false -> {false, L};
	true -> bind_lits(Vp, Ls)
    end;
bind_lits(Vp, [_|Ls]) ->
    bind_lits(Vp, Ls);
bind_lits(_Vp, []) ->
    true.

%% ------------------------------------------------------------------
%% The interpolant of the refutation
%% ------------------------------------------------------------------

%% the state of the computation
-record(st, { vp,
	      a    :: map(),   %% Cix => true for the clauses of A
	      vb   :: map(),   %% Var => true for the variables B knows
	      part :: map(),   %% afacts, bfacts: the facts bound directly
	      folded = #{} :: map(),  %% Id => folded clause (cnf)
	      cixs = #{} :: map(),    %% Id => Cix
	      steps = #{} :: map(),   %% N => learnt clause
	      chains = #{} :: map(),  %% N => chain
	      nodes = #{} :: map(),   %% node id => {Op, Refs}
	      next = 1,
	      memo = #{} :: map() }).

%% from the replay: the interpolant of the step that derived the
%% empty clause
interpolant(P, Vp, Part, N) ->
    {Cnf, _} = varp_proof:cnf(P),
    St0 = st(Vp, Part),
    St1 = St0#st{ folded = maps:from_list(Cnf),
		  cixs = varp_proof:cixs(P),
		  steps = varp_proof:step_clauses(P),
		  chains = maps:from_list(varp_proof:chains(P)) },
    {Root, St2} = itp_step(N, St1),
    {Root, St2#st.nodes}.

%% without a search: the conflict of level 0.  L is the literal whose
%% bind fell (its negation a fact with a reason), undefined when bcp
%% found a clause false
conflict(Vp, Part, L) ->
    St0 = st(Vp, Part),
    {Root, St1} =
	case L of
	    undefined ->
		Cix = varp_nif:conflicting_clause(Vp),
		Lits = varp_nif:get_clause(Vp, Cix, undefined, true),
		{I0, St} = itp_orig(Cix, Lits, St0),
		resolve_facts(Lits, I0, St);
	    _ ->
		{IU, St} = itp_unit(L, St0),
		{IF, Stb} = itp_fact(abs(L), St),
		combine(abs(L), IU, IF, Stb)
	end,
    {Root, St1#st.nodes}.

st(Vp, Part = #{ a := A, bfacts := BFacts }) ->
    %% what B knows: the variables of every clause that is not A's,
    %% and the facts B bound
    VB = lists:foldl(
	   fun(Cix, M) ->
		   case maps:is_key(Cix, A) of
		       true -> M;
		       false ->
			   case varp_nif:get_clause(Vp, Cix, undefined, true) of
			       Lits when is_list(Lits) ->
				   lists:foldl(fun(L, M1) -> M1#{ abs(L) => true } end, M, Lits);
			       _ -> M
			   end
		   end
	   end, BFacts, set_clauses(Vp, ?DELTA)),
    #st{ vp = Vp, a = A, vb = VB, part = Part }.

%% an original clause by its index: A's literals over B's variables,
%% B's clause true
itp_orig(Cix, Lits, St = #st{ a = A, vb = VB }) ->
    case maps:is_key(Cix, A) of
	true -> mk('or', [{lit, L} || L <- Lits, maps:is_key(abs(L), VB)], St);
	false -> {true, St}
    end.

%% a unit bound directly, as a clause of its side
itp_unit(L, St = #st{ vb = VB, part = #{ afacts := AF } }) ->
    case maps:is_key(abs(L), AF) of
	true ->
	    case maps:is_key(abs(L), VB) of
		true -> {{lit, L}, St};
		false -> {false, St}
	    end;
	false ->
	    {true, St}
    end.

%% a fact of the build: derived from its reason clause and the facts
%% of that clause's other literals, or bound directly by a side
itp_fact(V, St = #st{ memo = Memo }) when is_map_key({fact, V}, Memo) ->
    {maps:get({fact, V}, Memo), St};
itp_fact(V, St = #st{ vp = Vp }) ->
    L = case varp_nif:value(Vp, V) of
	    true -> V;
	    false -> -V;
	    undefined -> throw({interpolate, {unbound_fact, V}})
	end,
    {I, St1} =
	case varp_nif:implication_clause(Vp, V) of
	    Cix when is_integer(Cix), Cix >= 0 ->
		Lits = varp_nif:get_clause(Vp, Cix, undefined, true),
		{I0, Sta} = itp_orig(Cix, Lits, St),
		resolve_facts([X || X <- Lits, abs(X) =/= V], I0, Sta);
	    _ ->
		itp_unit(L, St)
	end,
    {I, St1#st{ memo = maps:put({fact, V}, I, St1#st.memo) }}.

%% resolve an interpolant with the facts of literals false at level 0
resolve_facts([L|Ls], I, St) ->
    {IF, St1} = itp_fact(abs(L), St),
    {I1, St2} = combine(abs(L), I, IF, St1),
    resolve_facts(Ls, I1, St2);
resolve_facts([], I, St) ->
    {I, St}.

%% a folded clause of the cnf: its raw clause resolved with the facts
%% of the literals the fold removed
itp_folded(Id, St = #st{ memo = Memo }) when is_map_key({fold, Id}, Memo) ->
    {maps:get({fold, Id}, Memo), St};
itp_folded(Id, St = #st{ vp = Vp, cixs = Cixs, folded = Folded }) ->
    Cix = maps:get(Id, Cixs),
    Raw = varp_nif:get_clause(Vp, Cix, undefined, true),
    {I0, St1} = itp_orig(Cix, Raw, St),
    {I, St2} = resolve_facts(Raw -- maps:get(Id, Folded), I0, St1),
    {I, St2#st{ memo = maps:put({fold, Id}, I, St2#st.memo) }}.

%% a learnt clause: the chain replayed as a linear resolution from
%% the conflicting clause (last in the chain) back through the
%% reasons, the pivot the variable the two sides disagree on
itp_step(N, St = #st{ memo = Memo }) when is_map_key({step, N}, Memo) ->
    {maps:get({step, N}, Memo), St};
itp_step(N, St = #st{ chains = Chains }) ->
    case maps:find(N, Chains) of
	error -> throw({interpolate, {no_chain, N}});
	{ok, Chain} ->
	    [Last | Rest] = lists:reverse(Chain),
	    {I0, St1} = itp_ref(Last, St),
	    {I, _Resolvent, St2} =
		lists:foldl(
		  fun(Ref, {I1, Res, S}) ->
			  Lits = lits(Ref, S),
			  case [L || L <- Res, lists:member(-L, Lits)] of
			      [] ->
				  %% nothing to resolve on: the clause
				  %% was not needed after all
				  {I1, Res, S};
			      [Pivot|_] ->
				  {IR, S1} = itp_ref(Ref, S),
				  {I2, S2} = combine(abs(Pivot), I1, IR, S1),
				  Res1 = lists:usort((Res -- [Pivot]) ++ (Lits -- [-Pivot])),
				  {I2, Res1, S2}
			  end
		  end, {I0, lits(Last, St1), St1}, Rest),
	    {I, St2#st{ memo = maps:put({step, N}, I, St2#st.memo) }}
    end.

itp_ref({original, Id}, St) -> itp_folded(Id, St);
itp_ref({learnt, M}, St) -> itp_step(M, St);
itp_ref({opaque, Cix}, _St) -> throw({interpolate, {opaque, Cix}}).

lits({original, Id}, #st{ folded = Folded }) -> maps:get(Id, Folded);
lits({learnt, M}, #st{ steps = Steps }) -> maps:get(M, Steps).

%% a resolution step on the pivot: B knows it -> and, A's own -> or
combine(Pivot, I1, I2, St = #st{ vb = VB }) ->
    case maps:is_key(Pivot, VB) of
	true -> mk('and', [I1, I2], St);
	false -> mk('or', [I1, I2], St)
    end.

%% a node, simplified: the neutral element dropped, the absorbing
%% one wins, a literal with its negation decides, one child is itself
mk(Op, Refs0, St = #st{ nodes = Nodes, next = Next }) ->
    {Neutral, Absorb} = case Op of
			    'and' -> {true, false};
			    'or' -> {false, true}
			end,
    Refs = lists:usort([R || R <- Refs0, R =/= Neutral]),
    Lits = [L || {lit, L} <- Refs],
    case lists:member(Absorb, Refs) orelse
	lists:any(fun(L) -> lists:member(-L, Lits) end, Lits) of
	true -> {Absorb, St};
	false ->
	    case Refs of
		[] -> {Neutral, St};
		[R] -> {R, St};
		_ ->
		    {{node, Next}, St#st{ nodes = Nodes#{ Next => {Op, Refs} },
					   next = Next + 1 }}
	    end
    end.

%% ------------------------------------------------------------------
%% By symbol: the leaves named, shifted from step 1 to step 0
%% ------------------------------------------------------------------

to_symbols({Root, Nodes}, Vp, GOpts) ->
    Times = maps:get(times, GOpts, #{}),
    Syms = symbols(Vp),
    Leaf = fun({lit, L}) ->
		   case maps:find(abs(L), Syms) of
		       {ok, {Name, Args, Bit, Neg, W}} ->
			   Pos = maps:get(Name, Times, length(Args) - 1),
			   case lists:nth(Pos + 1, Args) of
			       1 -> ok;
			       _ -> throw({interpolate, {not_step_one, Name, Args}})
			   end,
			   {Before, [_|After]} = lists:split(Pos, Args),
			   {lit, (L > 0) xor Neg, {Name, Before ++ [0] ++ After, Bit, W}};
		       error ->
			   throw({interpolate, {not_a_symbol, abs(L)}})
		   end;
	      (R) -> R
	   end,
    {Leaf(Root),
     maps:map(fun(_, {Op, Refs}) -> {Op, [Leaf(R) || R <- Refs]} end, Nodes)}.

%% Var => {Name, Args, Bit, Negated, Width} from the symbol table,
%% the width 0 for a boolean
symbols(Vp) ->
    symbols_(Vp, varp_nif:first_symbol(Vp), #{}).
symbols_(_Vp, false, Acc) -> Acc;
symbols_(Vp, Sym = {Name, Args}, Acc) ->
    Acc1 = case varp_nif:find_symbol(Vp, Sym) of
	       {_Type, L} when is_integer(L) ->
		   Acc#{ abs(L) => {Name, Args, 0, L < 0, 0} };
	       {_Type, Lits} when is_list(Lits) ->
		   {Acc0, _} = lists:foldl(
				 fun(L, {M, I}) when is_integer(L) ->
					 {M#{ abs(L) => {Name, Args, I, L < 0, length(Lits)} }, I + 1};
				    (_, {M, I}) -> {M, I + 1}
				 end, {Acc, 0}, Lits),
		   Acc0;
	       _ -> Acc
	   end,
    symbols_(Vp, varp_nif:next_symbol(Vp, Sym), Acc1).

%% the dag as a circuit in Bs: the literal of its root
build_dag({Root, Nodes}, Bs) ->
    {L, {Bs1, _Memo}} = build_ref(Root, Nodes, {Bs, #{}}),
    {L, Bs1}.

build_ref(B, _Nodes, Acc) when is_boolean(B) ->
    {B, Acc};
build_ref({lit, Pos, {Name, Args, Bit, _W}}, _Nodes, {Bs, Memo}) ->
    {V, Bs1} = varp_formula:build({p, Name, [{const, A} || A <- Args]}, Bs),
    L = case V of
	    {bool, X} -> X;
	    {_Type, _Width, Xs} -> lists:nth(Bit + 1, Xs)
	end,
    {neg(L, Pos), {Bs1, Memo}};
build_ref({node, Id}, _Nodes, Acc = {_, Memo}) when is_map_key(Id, Memo) ->
    {maps:get(Id, Memo), Acc};
build_ref({node, Id}, Nodes, Acc) ->
    {Op, Refs} = maps:get(Id, Nodes),
    {Lits, {Bs, Memo}} = lists:mapfoldl(fun(R, A) -> build_ref(R, Nodes, A) end, Acc, Refs),
    L = case Op of
	    'and' -> varp_circuit:all(Bs#bs.vp, Lits);
	    'or' -> varp_circuit:any(Bs#bs.vp, Lits)
	end,
    {L, {Bs, Memo#{ Id => L }}}.

neg(true, false) -> false;
neg(false, false) -> true;
neg(L, false) when is_integer(L) -> -L;
neg(L, true) -> L.

%% ------------------------------------------------------------------
%% The fixpoint check: does the new image imply the states so far?
%% ------------------------------------------------------------------

-spec implies(dag(), [disjunct()], map(), list(), list(), map()) -> boolean().
implies(Dag, R, Info, As, Do, GOpts) ->
    Bs0 = varp_formula:new(GOpts#{ proof_output => none }),
    try
	Bs1 = varp_formula:build_assignment_defs(As, Bs0),
	Vp = Bs1#bs.vp,
	{RLits, Bs2} =
	    lists:mapfoldl(
	      fun(init, B) ->
		      {{bool, L}, B1} = varp_formula:build(varp_system:init_formula(Info), B),
		      {L, B1};
		 ({itp, D}, B) ->
		      build_dag(D, B)
	      end, Bs1, R),
	{IL, Bs3} = build_dag(Dag, Bs2),
	%% I and not R satisfiable: not implied
	case varp_circuit:all(Vp, [IL | [neg(L, false) || L <- RLits]]) of
	    false -> true;
	    true -> false;
	    Main ->
		case varp_nif:bind(Vp, Main) andalso varp_nif:bcp(Vp) of
		    false -> true;
		    true ->
			Bs4 = varp:set_global_timeout(Bs3#bs{ main = true },
						      maps:get(timeout, GOpts, infinity)),
			{Res, Acc, _} = varp:do(Do, [], Bs4),
			case Res of
			    _ when Res =:= ?INCONSISTENT; Res =:= ?DONE; Res =:= ?CONTINUE ->
				models(Acc) =:= [];
			    _ -> false
			end
		end
	end
    catch
	throw:contradiction -> true
    end.

%% the gates of an interpolant
size({_Root, Nodes}) -> maps:size(Nodes).

%% ------------------------------------------------------------------
%% The certificate of a proof by interpolation: a varp file that
%% imports the system and whose formula is unsatisfiable exactly when
%% the states R the proof closed are an inductive invariant that
%% implies the property.  R is the initial states or the images; a
%% dag node referred to more than once is a declared variable
%% itp<Image>_<Id>(t) defined by an equivalence (Tseitin), so the
%% text stays the size of the dag.  bmc --invariant writes it; `varp
%% sat bj <file>' answering % 0 checks it with nothing of the
%% interpolation involved.
%% ------------------------------------------------------------------
certificate(R, Info = #{ name := SysName, init := InitName, next := NextName },
	    Kind, GOpts) ->
    Defs = maps:get(defs, GOpts, #{}),
    Times = maps:get(times, GOpts, #{}),
    T = <<"t">>,
    Init = case maps:find({InitName, 1}, Defs) of
	       {ok, [{[T0], Body}]} -> varp_format:format_expr(subst(T0, T, Body), []);
	       _ -> throw({interpolate, {no_init, InitName}})
	   end,
    {Kind, P0} = lists:keyfind(Kind, 1, maps:get(props, Info)),
    Prop = varp_format:format_expr(subst(<<"$t">>, T, P0), []),
    Images = [format_dag(Dag, I, Times, T)
	      || {I, {itp, Dag}} <- lists:zip(lists:seq(1, length(R) - 1), tl(R))],
    Declares = lists:append([D || {D, _, _} <- Images]),
    Equivs = lists:append([E || {_, E, _} <- Images]),
    Exprs = [X || {_, _, X} <- Images],
    File = maps:get(file, GOpts, ""),
    ["// Inductive invariant found by bmc --interpolate for system ", SysName,
     ", property\n//   ", atom_to_list(Kind), " ", Prop, "\n",
     "// Check: varp sat bj <this file>.  % 0 (unsatisfiable) means the invariant\n",
     "// holds initially, is kept by every step and implies the property, so the\n",
     "// property holds in every reachable state.  ", integer_to_list(length(Exprs)),
     " images, ", integer_to_list(length(Declares)), " shared nodes.\n",
     "import \"", File, "\";\n",
     case Declares of
	 [] -> "";
	 _ -> ["declare ", lists:join(", ", [[N, "(t)"] || N <- Declares]), ";\n"]
     end,
     "define itp_defs(t) true", [[" and\n  (", E, ")"] || E <- Equivs], ";\n",
     "define itp_inv(t) true and\n  (", lists:join(" or\n   ", [Init | Exprs]), ");\n",
     "define itp_prop(t) true and ",
     case Kind of invariant -> Prop; reach -> ["not ", Prop] end, ";\n",
     "// the base case, the step, the property\n",
     "(", InitName, "(0) and itp_defs(0) and not itp_inv(0)) or\n",
     "(itp_defs(0) and itp_defs(1) and itp_inv(0) and ", NextName,
     "(1) and not itp_inv(1)) or\n",
     "(itp_defs(0) and itp_inv(0) and not itp_prop(0))\n"].

%% From for To in an expression
subst(From, To, From) -> To;
subst(From, To, L) when is_list(L) -> [subst(From, To, X) || X <- L];
subst(From, To, Tu) when is_tuple(Tu) ->
    list_to_tuple([subst(From, To, X) || X <- tuple_to_list(Tu)]);
subst(_From, _To, X) -> X.

%% a dag as {Declares, Equivalences, Expr}: the shared nodes declared
%% and defined, the rest inline
format_dag({Root, Nodes}, Img, Times, T) ->
    %% how often each node is referred to
    Refs = lists:foldl(fun({node, Id}, M) -> maps:update_with(Id, fun(N) -> N + 1 end, 1, M);
			  (_, M) -> M
		       end, #{},
		       [Root | lists:append([Rs || {_, Rs} <- maps:values(Nodes)])]),
    Shared = [Id || Id <- lists:sort(maps:keys(Nodes)), maps:get(Id, Refs, 0) > 1],
    Name = fun(Id) -> ["itp", integer_to_list(Img), "_", integer_to_list(Id)] end,
    St = #{ nodes => Nodes, times => Times, shared => Shared, name => Name, t => T },
    {[Name(Id) || Id <- Shared],
     [[Name(Id), "(t) == ", format_node(Id, St)] || Id <- Shared],
     format_ref(Root, St)}.

format_node(Id, St = #{ nodes := Nodes }) ->
    {Op, Refs} = maps:get(Id, Nodes),
    Sep = case Op of 'and' -> " and "; 'or' -> " or " end,
    ["(", lists:join(Sep, [format_ref(R, St) || R <- Refs]), ")"].

format_ref(true, _St) -> "true";
format_ref(false, _St) -> "false";
format_ref({lit, Pos, {Name, Args, Bit, W}}, #{ times := Times, t := T }) ->
    TPos = maps:get(Name, Times, length(Args) - 1),
    {Before, [_|After]} = lists:split(TPos, Args),
    As = [integer_to_list(A) || A <- Before] ++ [binary_to_list(T)]
	++ [integer_to_list(A) || A <- After],
    Atom = [binary_to_list(Name), "(", lists:join(",", As), ")"],
    case {W, Pos} of
	{0, true} -> Atom;
	{0, false} -> ["not ", Atom];
	{_, true} -> ["((", Atom, " & ", integer_to_list(1 bsl Bit), ") != 0)"];
	{_, false} -> ["((", Atom, " & ", integer_to_list(1 bsl Bit), ") == 0)"]
    end;
format_ref({node, Id}, St = #{ shared := Shared, name := Name }) ->
    case lists:member(Id, Shared) of
	true -> [Name(Id), "(t)"];
	false -> format_node(Id, St)
    end.
