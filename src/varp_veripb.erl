%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2026, Tony Rogvall
%%% @doc
%%%    VeriPB out of the replayed proof log (--veripb <base>).
%%%
%%%    VeriPB is the proof format of the pseudo-Boolean world: the
%%%    formula is an OPB file, the proof a list of steps that each
%%%    derive one constraint and give it the next id.  'rup' derives
%%%    a constraint by reverse unit propagation, with PB propagation,
%%%    optionally restricted to hinted constraint ids; 'pol' derives
%%%    one by cutting planes (add, multiply, divide, saturate), the
%%%    step learnt rules and --eliminate rows will need; 'del id'
%%%    removes constraints.  The conclusion names the contradiction.
%%%
%%%    <base>.opb is the formula as the replay's clone held it before
%%%    the search, folded at level 0: the clauses as >= 1 constraints
%%%    (ids 1..Nc, the same ids as <base>.cnf of --lrat) and then the
%%%    rules, a >= rule as itself and an equality rule as the two
%%%    inequalities, guarded ones the way the opb plugin writes them
%%%    with a split variable.  Variables are varp's own numbers as
%%%    x<n>, split variables numbered above them.  Every learnt
%%%    clause of the log is a rup step; its hints are the chain the
%%%    replay recovered when every antecedent is a clause, and left
%%%    out when a rule propagated on the way (the chain is opaque
%%%    there and VeriPB does the full propagation itself).  The empty
%%%    clause is "rup >= 1 ;", the contradiction of the conclusion.
%%% @end

-module(varp_veripb).

-export([write/2]).

%% write <Base>.opb and <Base>.pbp; {ok, Constraints, Steps}
write(P, Base) ->
    {Clauses, MaxVar} = varp_proof:cnf(P),
    {RuleLines, _Fresh} =
	lists:mapfoldl(fun(R, F) -> rule_lines(R, F) end, MaxVar + 1, varp_proof:rules(P)),
    Lines = [constraint([{1, L} || L <- Lits], ">=", 1) || {_Id, Lits} <- Clauses]
	++ lists:append(RuleLines),
    N = length(Lines),
    ok = file:write_file(Base ++ ".opb",
			 [io_lib:format("* #variable= ~w #constraint= ~w\n", [MaxVar, N]),
			  "* varp: the formula as built, folded at level 0; "
			  "clauses first, then the rules\n",
			  Lines]),
    Chains = maps:from_list(varp_proof:chains(P)),
    Given = varp_proof:given(P),
    %% a rule explains its propagations to the search, not to the
    %% replay's walk, so with rules about the chains are not whole:
    %% no hints then, VeriPB propagates over everything itself
    Hinted = RuleLines =:= [],
    {Steps, {NextId, _Learnt}} =
	lists:mapfoldl(
	  fun({S, a, Clause}, {Id, Map}) ->
		  case maps:is_key(S, Given) of
		      true -> {[], {Id, Map}};
		      false ->
			  Chain = maps:get(S, Chains, []),
			  Hints = case Hinted andalso
				      lists:all(fun(R) -> element(1, R) =/= opaque end, Chain) of
				      true -> [[" ", integer_to_list(hint(R, Map))] || R <- Chain];
				      false -> []
				  end,
			  Line = ["rup ", terms([{1, L} || L <- Clause]), ">= 1 ;", Hints, "\n"],
			  {Line, {Id + 1, Map#{ S => Id, lists:sort(Clause) => Id }}}
		  end;
	     ({_S, d, Clause}, {Id, Map}) ->
		  case maps:find(lists:sort(Clause), Map) of
		      {ok, Did} ->
			  {["del id ", integer_to_list(Did), "\n"],
			   {Id, maps:remove(lists:sort(Clause), Map)}};
		      error ->
			  {[], {Id, Map}}
		  end
	  end, {N + 1, #{}}, varp_proof:steps(P)),
    Contradiction = NextId - 1,
    ok = file:write_file(Base ++ ".pbp",
			 ["pseudo-Boolean proof version 2.0\n",
			  io_lib:format("f ~w\n", [N]),
			  Steps,
			  "output NONE\n",
			  io_lib:format("conclusion UNSAT : ~w\n", [Contradiction]),
			  "end pseudo-Boolean proof\n"]),
    {ok, N, length([S || S <- Steps, S =/= []])}.

hint({original, Id}, _Map) -> Id;
hint({learnt, S}, Map) -> maps:get(S, Map).

%% a rule of the snapshot as OPB lines; Fresh numbers split variables
rule_lines(#{ terms := Ts, c := C, eq := true, g := G }, Fresh) ->
    Hi = lists:sum([A || {A, _} <- Ts]),
    Neg = [{-A, L} || {A, L} <- Ts],
    if C < 0; C > Hi ->
	    %% cannot hold: the guard is false (true: the formula is
	    %% false, which the clauses say in their own way)
	    case G of
		true -> {[constraint([], ">=", 1)], Fresh};
		false -> {[], Fresh};
		_ -> {[constraint([{1, -G}], ">=", 1)], Fresh}
	    end;
       Ts =:= [] ->
	    case G of
		true -> {[], Fresh};
		false -> {[constraint([], ">=", 1)], Fresh};
		_ -> {[constraint([{1, G}], ">=", 1)], Fresh}
	    end;
       G =:= true ->
	    {[constraint(Ts, ">=", C), constraint(Neg, ">=", -C)], Fresh};
       true ->
	    D = Fresh,                              %% d <-> sum > c
	    L1 = constraint(Ts ++ [{C + 1, -D}], ">=", C + 1),
	    L2 = constraint(Neg ++ [{Hi - C, D}], ">=", -C),
	    case G of
		false ->
		    {[L1, L2, constraint(Neg ++ [{Hi - C + 1, D}], ">=", 1 - C)], Fresh + 1};
		_ ->
		    {[L1, L2,
		      constraint(Ts ++ [{C, -G}], ">=", C),
		      constraint(Neg ++ [{Hi - C, -G}], ">=", -C),
		      constraint(Neg ++ [{Hi - C + 1, G}, {Hi - C + 1, D}], ">=", 1 - C)],
		     Fresh + 1}
	    end
    end;
rule_lines(#{ terms := Ts, c := C }, Fresh) ->
    if C =< 0 -> {[], Fresh};
       Ts =:= [] -> {[constraint([], ">=", 1)], Fresh};
       true -> {[constraint(Ts, ">=", C)], Fresh}
    end.

constraint(Ts, Op, C) ->
    [terms(Ts), Op, " ", integer_to_list(C), " ;\n"].

terms(Ts) ->
    [[if A < 0 -> ""; true -> "+" end, integer_to_list(A), " ",
      if L < 0 -> "~"; true -> "" end, "x", integer_to_list(abs(L)), " "]
     || {A, L} <- Ts].
