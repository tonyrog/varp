%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2026, Tony Rogvall
%%% @doc
%%%    The proof log in memory, and its replay (--proof-output memory).
%%%
%%%    The log is the DRUP trace the text and binary outputs write:
%%%    'a' for a learnt clause, 'd' for a deleted one, the empty
%%%    clause last when the search refuted the formula.  It says what
%%%    was derived, not from what.  The replay recovers the from:
%%%    before the search a clone of the built formula is taken (its
%%%    clauses and the level-0 bindings of the build, none of the
%%%    search's), and every learnt clause is checked against it in
%%%    order by RUP: bind the clause's negation, propagate, demand a
%%%    conflict.  The implication graph of that conflict names the
%%%    clauses that made it, the antecedents: the resolution chain
%%%    drat-trim recovers the same way.  Then the clause is added, as
%%%    the search added it, and a deletion is replayed as one.
%%%
%%%    With the chains in hand, the refutation is marked backwards
%%%    from the empty clause: the learnt clauses it rests on and, at
%%%    the bottom, the original clauses it used, the core.  The log,
%%%    the chains and the core stay in the table for whoever asks
%%%    (core/1, chains/1): an unsat core to explain a % 0 by, a proof
%%%    to write as LRAT, the material of an interpolant.
%%%
%%%    One search only: the clone is the formula as built, so bmc's
%%%    later bounds, a saturate before the search (its facts are not
%%%    logged) and the imports of par are outside it; a step the clone
%%%    cannot derive is reported, not trusted.
%%% @end

-module(varp_proof).

-export([open/0, close/1, add/3, steps/1]).
-export([clone/2, replay/2]).
-export([core/1, chains/1, cnf/1, rules/1, given/1, format_summary/1]).
-export([cixs/1, refuted_step/1, step_clauses/1]).

-include("varp.hrl").

%% the table: {N, a|d, Clause} steps under integer keys, the clone
%% under clone, the replay results under core and {chain, N}
open() ->
    T = ets:new(varp_proof, [ordered_set, public]),
    ets:insert(T, {next, 0}),
    {memory, T}.

close({memory, T}) ->
    ets:delete(T).   %% the clone is a resource, freed with the table

add({memory, T}, Kind, Clause) when Kind =:= a; Kind =:= d ->
    N = ets:update_counter(T, next, 1),
    ets:insert(T, {N, Kind, Clause}),
    ok.

%% the steps in order
steps({memory, T}) ->
    [S || S={N,_,_} <- ets:tab2list(T), is_integer(N)].

%% the formula before the search: its clauses, the bindings of the
%% build.  Learnt clauses pass through alpha before gamma, so alpha
%% is clean here too.
clone({memory, T}, Vp) ->
    C = varp_nif:clone(Vp, #{ level => 0, set => [alpha, beta, delta],
			      queue => false }),
    ets:insert(T, {clone, C}),
    ok.

core({memory, T}) ->
    case ets:lookup(T, core) of
	[{core, Core}] -> Core;
	[] -> undefined
    end.

chains({memory, T}) ->
    [{N, Ch} || {{chain, N}, Ch} <- ets:tab2list(T)].

%% the formula as the clone held it before the search, folded at
%% level 0: {[{Id, Lits}], MaxVar}
cnf({memory, T}) ->
    case ets:lookup(T, cnf) of
	[{cnf, Clauses, MaxVar}] -> {Clauses, MaxVar};
	[] -> {[], 0}
    end.

%% the rules of the clone before the search, folded at level 0:
%% [#{terms, c, eq, g}] with the guard's value when it has one
rules({memory, T}) ->
    case ets:lookup(T, rules) of
	[{rules, Rs}] -> Rs;
	[] -> []
    end.

%% the clause index in the clone (and in the instance it was taken
%% from: a clone keeps the indices) of every clause of the cnf,
%% #{Id => Cix}
cixs({memory, T}) ->
    case ets:lookup(T, cixs) of
	[{cixs, M}] -> M;
	[] -> #{}
    end.

%% the step that derived the empty clause, or false
refuted_step({memory, T}) ->
    case ets:lookup(T, refuted_step) of
	[{refuted_step, N}] -> N;
	[] -> false
    end.

%% the learnt clauses by step, #{N => Clause}
step_clauses(P) ->
    maps:from_list([{N, C} || {N, a, C} <- steps(P)]).

%% the steps that were true by a fact of the build, #{N => true}
given({memory, T}) ->
    maps:from_list([{N, true} || {{given, N}, true} <- ets:tab2list(T)]).

%% ------------------------------------------------------------------
%% Replay
%% ------------------------------------------------------------------

%% replay the log against the clone; the summary, or an error
replay(P = {memory, _T}, Bs) ->
    T0 = erlang:monotonic_time(),
    Summary0 = replay_(P, Bs),
    T1 = erlang:monotonic_time(),
    Summary = Summary0#{ time => erlang:convert_time_unit(T1-T0, native, millisecond) / 1000 },
    put(varp_proof_summary, Summary),   %% for the tests
    Summary.

%% the log is replayed when it ends in the empty clause; a search
%% that found a model or ran out of time has nothing to refute, its
%% learnt clauses are counted and left
replay_(P = {memory, T}, Bs) ->
    Refutes = lists:member({a, []}, [{K, C} || {_, K, C} <- steps(P)]),
    case ets:lookup(T, clone) of
	[] -> {error, no_clone};
	[{clone, _Vp}] when not Refutes ->
	    #{ steps => length([N || {N, a, _} <- steps(P)]),
	       deleted => length([N || {N, d, _} <- steps(P)]),
	       checked => 0, deferred => 0, failed => [], refuted => false,
	       used => [], core => [], originals => 0, replayed => false };
	[{clone, Vp}] ->
	    %% the search starts by asserting the formula's main
	    %% literal; the clone was taken before that
	    case Bs#bs.main of
		Main when is_integer(Main) ->
		    varp_nif:bind(Vp, Main),
		    varp_nif:bcp(Vp);
		_ -> ok
	    end,
	    Ids = snapshot(T, Vp),
	    Steps = steps(P),
	    St0 = #{ vp => Vp, bs => Bs, t => T,
		     ids => Ids,        %% Cix => Id of an original clause (cnf)
		     learnt => #{},     %% Cix => N of the learnt clause it holds
		     units => #{},      %% Var => N of a learnt unit, bound at level 0
		     conflict => false, %% the chain of a level-0 conflict, once there is one
		     checked => 0, failed => [], deleted => 0, deferred => 0,
		     pending => [],     %% steps not derivable yet
		     refuted => false, originals => 0 },
	    St1 = lists:foldl(fun(S, A) -> step(S, A) end, St0, Steps),
	    %% what is still pending at the end is not derivable at all
	    St = St1#{ failed => [N || {N,_,_} <- maps:get(pending, St1)]
		       ++ maps:get(failed, St1) },
	    debug_failed(St),
	    debug_opaque(St),
	    Summary = mark(St),
	    ets:insert(T, {refuted_step, maps:get(refuted, St)}),
	    ets:insert(T, {core, maps:get(core, Summary)}),
	    ets:insert(T, {summary, Summary}),
	    Summary
    end.

%% The log is written when a learnt clause is installed, in batches
%% at the restart point, not when it was derived: a clause may be
%% logged before one it was derived with.  A clause the clone cannot
%% derive yet is deferred and tried again after every installed
%% clause; the derivations are acyclic, so the order comes out.
step(S = {N, a, Clause}, St = #{ vp := Vp }) ->
    case rup(Vp, Clause, St) of
	{true, Chain} ->
	    St1 = install(N, Clause, Chain, St#{ checked => maps:get(checked, St) + 1 }),
	    retry(St1);
	{false, _} ->
	    St#{ pending => maps:get(pending, St) ++ [S],
		 deferred => maps:get(deferred, St) + 1 }
    end;
step({_N, d, Clause}, St = #{ vp := Vp }) ->
    case varp_nif:find_clause(Vp, Clause) of
	false -> St;
	Cix ->
	    varp_nif:del_clause(Vp, Cix),
	    St#{ learnt => maps:remove(Cix, maps:get(learnt, St)),
		 deleted => maps:get(deleted, St) + 1 }
    end.

%% the pending steps, until none of them gives
retry(St = #{ pending := [] }) -> St;
retry(St = #{ pending := Pending, vp := Vp }) ->
    {St1, Left, Progress} =
	lists:foldl(
	  fun(S = {N, a, Clause}, {A, L, P}) ->
		  case rup(Vp, Clause, A) of
		      {true, Chain} ->
			  {install(N, Clause, Chain, A#{ checked => maps:get(checked, A) + 1 }),
			   L, true};
		      {false, _} ->
			  {A, [S|L], P}
		  end
	  end, {St#{ pending => [] }, [], false}, Pending),
    St2 = St1#{ pending => lists:reverse(Left) },
    case Progress of
	true -> retry(St2);
	false -> St2
    end.

install(N, _Clause, given, St) ->
    %% true by a fact of the build: no step of the proof, nothing
    %% can rest on it (a true clause propagates nothing)
    ets:insert(maps:get(t, St), {{given, N}, true}),
    St;
install(N, Clause, Chain, St = #{ vp := Vp }) ->
    ets:insert(maps:get(t, St), {{chain, N}, Chain}),
    case Clause of
	[] ->
	    St#{ refuted => N };
	[L] ->
	    %% a unit binds at level 0 without a reason clause: the
	    %% step is remembered by its variable
	    varp_nif:add_clause(Vp, Clause, ?GAMMA),
	    St1 = St#{ units => maps:put(abs(L), N, maps:get(units, St)) },
	    level0_conflict(varp_nif:bcp(Vp), St1);
	_ ->
	    %% as the search added it: into gamma
	    St1 = case varp_nif:add_clause(Vp, Clause, ?GAMMA) of
		      Cix when is_integer(Cix) ->
			  St#{ learnt => maps:put(Cix, N, maps:get(learnt, St)) };
		      {true, Cix} when is_integer(Cix) ->
			  St#{ learnt => maps:put(Cix, N, maps:get(learnt, St)) };
		      _ ->
			  %% a clause already true: no index of its own
			  St
		  end,
	    level0_conflict(varp_nif:bcp(Vp), St1)
    end.

%% an install that made level 0 fall over: that conflict's chain is
%% the derivation of the empty clause to come
level0_conflict(true, St) -> St;
level0_conflict(false, St = #{ conflict := false, vp := Vp }) ->
    St#{ conflict => antecedents(Vp, [], St) };
level0_conflict(false, St) -> St.

%% the original clauses of the clone, folded at level 0 and numbered
%% 1..N in {cnf, Clauses, MaxVar}; the map Cix => Id comes back
snapshot(T, Vp) ->
    Cixs = lists:append([set_clauses(Vp, S) || S <- [?DELTA, ?BETA, ?ALPHA]]),
    {Clauses, Ids, MaxVar, _} =
	lists:foldl(
	  fun(Cix, Acc = {Cs, Ids, Max, Id}) ->
		  case varp_nif:get_clause(Vp, Cix, undefined, true) of
		      Lits when is_list(Lits) ->
			  case fold(Vp, Lits, []) of
			      true -> Acc;
			      Lits1 ->
				  Max1 = lists:max([Max | [abs(L) || L <- Lits1]]),
				  {[{Id, Lits1}|Cs], Ids#{ Cix => Id }, Max1, Id + 1}
			  end;
		      _ -> Acc
		  end
	  end, {[], #{}, 0, 1}, Cixs),
    ets:insert(T, {cnf, lists:reverse(Clauses), MaxVar}),
    ets:insert(T, {cixs, maps:from_list([{Id, Cix} || {Cix, Id} <- maps:to_list(Ids)])}),
    ets:insert(T, {rules, snapshot_rules(Vp, 0, varp_nif:rule_count(Vp), [])}),
    Ids.

snapshot_rules(_Vp, Rix, Count, Acc) when Rix >= Count ->
    lists:reverse(Acc);
snapshot_rules(Vp, Rix, Count, Acc) ->
    case varp_nif:get_rule(Vp, Rix) of
	false -> snapshot_rules(Vp, Rix + 1, Count, Acc);
	#{ terms := Ts0, c := C0 } = R ->
	    {Ts, C} = lists:foldr(
			fun({A, L}, {Acc1, C1}) ->
				case varp_nif:value(Vp, L) of
				    true -> {Acc1, C1 - A};
				    false -> {Acc1, C1};
				    undefined -> {[{A, L} | Acc1], C1}
				end
			end, {[], C0}, Ts0),
	    R1 = case R of
		     #{ eq := true, g := G } ->
			 G1 = case G of
				  _ when is_boolean(G) -> G;
				  _ -> case varp_nif:value(Vp, G) of
					   undefined -> G;
					   B -> B
				       end
			      end,
			 #{ terms => Ts, c => C, eq => true, g => G1 };
		     _ -> #{ terms => Ts, c => C }
		 end,
	    snapshot_rules(Vp, Rix + 1, Count, [R1 | Acc])
    end.

set_clauses(Vp, Set) ->
    set_clauses_(Vp, varp_nif:clauseset_first(Vp, Set), []).

set_clauses_(_Vp, false, Acc) -> lists:reverse(Acc);
set_clauses_(Vp, Cix, Acc) ->
    set_clauses_(Vp, varp_nif:clauseset_next(Vp, Cix), [Cix|Acc]).

%% a clause under the level-0 values: true, or its open literals
fold(Vp, [L|Ls], Acc) ->
    case varp_nif:value(Vp, L) of
	true -> true;
	false -> fold(Vp, Ls, Acc);
	undefined -> fold(Vp, Ls, [L|Acc])
    end;
fold(_Vp, [], Acc) ->
    lists:reverse(Acc).

%% RUP: the clause's negation propagates to a conflict.  The chain is
%% the antecedents as {learnt, N} | {original, Cix}, the conflicting
%% clause first.
rup(_Vp, [], #{ conflict := Chain }) when Chain =/= false ->
    %% the empty clause: the formula fell over at level 0 when a
    %% learnt clause was installed, that conflict is its derivation
    {true, Chain};
rup(Vp, Clause, St) ->
    L0 = varp_nif:level(Vp),
    varp_nif:push(Vp),
    Res = try
	      case bind_neg(Vp, Clause) of
		  {satisfied, L} ->
		      %% a literal already true at level 0: by a learnt
		      %% unit, which is the whole derivation, or by a
		      %% fact of the build, which makes the clause given
		      case maps:find(abs(L), maps:get(units, St)) of
			  {ok, N} -> {true, [{learnt, N}]};
			  error -> {true, given}
		      end;
		  conflict ->
		      {true, antecedents(Vp, Clause, St)};
		  open ->
		      {false, []}
	      end
	  after
	      varp_nif:pop(Vp, L0)
	  end,
    Res.

bind_neg(Vp, [L|Ls]) ->
    case varp_nif:value(Vp, L) of
	true -> {satisfied, L};
	false -> bind_neg(Vp, Ls);
	undefined ->
	    case varp_nif:bind(Vp, -L) of
		false -> conflict;
		true -> bind_neg(Vp, Ls)
	    end
    end;
bind_neg(Vp, []) ->
    case varp_nif:bcp(Vp) of
	false -> conflict;
	true -> open
    end.

%% the clauses behind the conflict: the conflicting clause and,
%% through the implication graph, the reason of every literal that
%% was propagated at this level
antecedents(Vp, Clause, St) ->
    Decided = maps:from_list([{abs(L), true} || L <- Clause]),
    case varp_nif:conflicting_clause(Vp) of
	Cix when is_integer(Cix), Cix >= 0 ->
	    {Chain, _Seen} = walk([Cix], Vp, Decided, St, [], #{}),
	    lists:reverse(Chain);
	_ ->
	    %% the conflict came from a bind, not a clause: the
	    %% reasons of the literal are all there is
	    {Chain, _} = walk_lits([abs(L) || L <- Clause], Vp, Decided, St, [], #{}),
	    lists:reverse(Chain)
    end.

%% post-order: the reasons of a clause's literals before the clause,
%% so the chain reversed is an order in which every clause is unit
%% under the ones before it (what an LRAT hint list must be)
walk([Cix|Cixs], Vp, Decided, St, Chain, Seen) when is_map_key(Cix, Seen) ->
    walk(Cixs, Vp, Decided, St, Chain, Seen);
walk([Cix|Cixs], Vp, Decided, St, Chain, Seen) ->
    Seen1 = Seen#{ Cix => true },
    Clause = varp_nif:get_clause(Vp, Cix, undefined, true),
    Ref = case maps:find(Cix, maps:get(learnt, St)) of
	      {ok, N} -> {learnt, N};
	      error ->
		  case maps:find(Cix, maps:get(ids, St)) of
		      {ok, Id} -> {original, Id};
		      error when is_list(Clause) -> given;
		      error -> {opaque, Cix}   %% a rule
		  end
	  end,
    case Ref of
	given ->
	    %% a clause the snapshot folded away: it was true at level
	    %% 0 before the search, so what it propagated is a fact of
	    %% the formula as the proof sees it, not a step
	    walk(Cixs, Vp, Decided, St, Chain, Seen1);
	_ ->
	    Lits = if is_list(Clause) -> Clause; true -> [] end,
	    {Chain1, Seen2} = walk_lits([abs(L) || L <- Lits], Vp, Decided, St,
					Chain, Seen1),
	    walk(Cixs, Vp, Decided, St, [Ref|Chain1], Seen2)
    end;
walk([], _Vp, _Decided, _St, Chain, Seen) ->
    {Chain, Seen}.

%% the reasons of propagated variables (not the decided).  A binding
%% of the build has no reason in the clone (-1): given.  A level-0
%% binding made during the replay, a learnt unit or what it
%% propagated, has its clause and is followed.
walk_lits([X|Xs], Vp, Decided, St, Chain, Seen) ->
    case maps:is_key(X, Decided) of
	true ->
	    walk_lits(Xs, Vp, Decided, St, Chain, Seen);
	false ->
	    case varp_nif:implication_clause(Vp, X) of
		Cix when is_integer(Cix), Cix >= 0 ->
		    {Chain1, Seen1} = walk([Cix], Vp, Decided, St, Chain, Seen),
		    walk_lits(Xs, Vp, Decided, St, Chain1, Seen1);
		_ ->
		    case maps:find(X, maps:get(units, St)) of
			{ok, N} when not is_map_key({unit, N}, Seen) ->
			    walk_lits(Xs, Vp, Decided, St, [{learnt, N}|Chain],
				      Seen#{ {unit, N} => true });
			_ ->
			    walk_lits(Xs, Vp, Decided, St, Chain, Seen)
		    end
	    end
    end;
walk_lits([], _Vp, _Decided, _St, Chain, Seen) ->
    {Chain, Seen}.

%% the first steps the clone could not derive, with the values the
%% search and the clone hold for their literals (--log debug)
debug_failed(#{ failed := [] }) -> ok;
debug_failed(#{ failed := Failed, t := T, vp := Vp, bs := Bs }) ->
    case ?LOG_LEVEL_DEBUG =< maps:get(log, Bs#bs.option, ?LOG_LEVEL_NONE) of
	false -> ok;
	true ->
	    [begin
		 [{N, a, Clause}] = ets:lookup(T, N),
		 io:format("proof: step ~w not derivable: ~w\n"
			   "       search values ~w\n       clone values  ~w\n",
			   [N, Clause,
			    [varp_nif:value(Bs#bs.vp, L) || L <- Clause],
			    [varp_nif:value(Vp, L) || L <- Clause]])
	     end || N <- lists:sublist(lists:sort(Failed), 5)],
	    ok
    end.

%% antecedents the snapshot does not know (--log debug): a rule, or
%% a clause the snapshot missed
debug_opaque(#{ t := T, vp := Vp, bs := Bs }) ->
    case ?LOG_LEVEL_DEBUG =< maps:get(log, Bs#bs.option, ?LOG_LEVEL_NONE) of
	false -> ok;
	true ->
	    Op = lists:usort([Cix || {{chain, _}, Ch} <- ets:tab2list(T), {opaque, Cix} <- Ch]),
	    io:format("proof: ~w opaque antecedents\n", [length(Op)]),
	    [io:format("proof:   cix ~w set ~p clause ~p\n",
		       [Cix, catch varp_nif:clause_info(Vp, Cix, set),
			catch varp_nif:get_clause(Vp, Cix, undefined, true)])
	     || Cix <- lists:sublist(Op, 6)],
	    ok
    end.

%% ------------------------------------------------------------------
%% Marking: what the refutation rests on
%% ------------------------------------------------------------------

mark(St = #{ t := T, refuted := Refuted }) ->
    Steps = [N || {N, a, _} <- steps({memory, T})],
    {Used, Core} =
	case Refuted of
	    false -> {#{}, #{}};
	    N0 -> mark_([N0], T, #{}, #{})
	end,
    #{ steps => length(Steps),
       deleted => maps:get(deleted, St),
       checked => maps:get(checked, St),
       deferred => maps:get(deferred, St),
       failed => lists:reverse(maps:get(failed, St)),
       refuted => Refuted =/= false,
       used => lists:sort(maps:keys(Used)),
       core => lists:sort(maps:keys(Core)),
       %% the clauses of the formula as the proof sees them: folded at
       %% level 0, the count of <base>.cnf
       originals => length(element(1, cnf({memory, T}))),
       replayed => true }.

mark_([N|Ns], T, Used, Core) when is_map_key(N, Used) ->
    mark_(Ns, T, Used, Core);
mark_([N|Ns], T, Used, Core) ->
    Chain = case ets:lookup(T, {chain, N}) of
		[{_, Ch}] -> Ch;
		[] -> []
	    end,
    Learnt = [M || {learnt, M} <- Chain],
    Core1 = lists:foldl(fun(C, A) -> A#{ C => true } end, Core,
			[C || {original, C} <- Chain]),
    mark_(Learnt ++ Ns, T, Used#{ N => true }, Core1);
mark_([], _T, Used, Core) ->
    {Used, Core}.

format_summary(#{ steps := Steps, deleted := Del, replayed := false }) ->
    io_lib:format("proof: ~w learnt clauses, ~w deleted; no refutation, "
		  "nothing replayed", [Steps, Del]);
format_summary(S = #{ steps := Steps, deleted := Del, checked := Checked,
		      deferred := Deferred,
		      failed := Failed, refuted := Refuted, used := Used,
		      core := Core, originals := Originals }) ->
    [io_lib:format("proof: ~w learnt clauses, ~w deleted, ~w checked",
		   [Steps, Del, Checked]),
     case Deferred of
	 0 -> "";
	 _ -> io_lib:format(" (~w out of order)", [Deferred])
     end,
     case Failed of
	 [] -> "";
	 _ -> io_lib:format(", ~w not derivable from the formula alone",
			    [length(Failed)])
     end,
     case Refuted of
	 false -> "; no refutation";
	 true -> io_lib:format("; the refutation uses ~w learnt and ~w of ~w "
			       "original clauses",
			       [length(Used), length(Core), Originals])
     end,
     case maps:find(time, S) of
	 {ok, Time} -> io_lib:format(" (~.2fs)", [Time]);
	 error -> ""
     end].
