%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2026, Tony Rogvall
%%% @doc
%%%    LRAT out of the replayed proof log (--lrat <base>).
%%%
%%%    LRAT is DRAT with hints: every learnt clause names the clauses
%%%    it follows from, in an order where each one is unit under the
%%%    negation of the clause and what the earlier hints gave, the
%%%    last one falsified.  A checker needs no search, only unit
%%%    propagation along the hints, which is what makes the format
%%%    cheap to check and the checkers small enough to be verified.
%%%
%%%    The clauses are the formula as the replay's clone held it
%%%    before the search, folded at level 0: a clause with a true
%%%    literal is left out, a false literal is dropped.  They are
%%%    numbered 1..N in <base>.cnf (DIMACS, the variables varp's own
%%%    numbers).  A learnt clause logged as step S gets id N + S, so
%%%    ids increase with the log; a deletion names the id of the
%%%    clause it removes.  The hints are the antecedent chain the
%%%    replay recovered, in post-order of the implication graph:
%%%    the reason of a literal after the reasons of the literals it
%%%    was propagated from, the conflicting clause last.  check/2 is
%%%    a checker of our own for the tests and for a run without one
%%%    installed; lrat-check or cake_lpr read the same two files.
%%% @end

-module(varp_lrat).

-export([write/3, check/2]).

%% write <Base>.cnf and <Base>.lrat from the table of a replayed log
write(P, Base, _Summary) ->
    {Clauses, MaxVar} = varp_proof:cnf(P),      %% [{Id, Lits}] folded, ids 1..N
    N = length(Clauses),
    Cnf = [io_lib:format("p cnf ~w ~w\n", [MaxVar, N]) |
	   [[lists:join(" ", [integer_to_list(L) || L <- Lits]), " 0\n"]
	    || {_Id, Lits} <- Clauses]],
    ok = file:write_file(Base ++ ".cnf", Cnf),
    Chains = maps:from_list(varp_proof:chains(P)),
    Given = varp_proof:given(P),
    {Lines, _} =
	lists:mapfoldl(
	  fun({S, a, Clause}, Learnt) ->
		  case maps:is_key(S, Given) of
		      true ->
			  {[], Learnt};   %% true by a fact of the build: not a step
		      false ->
			  Id = N + S,
			  Hints = [hint(R, N) || R <- maps:get(S, Chains, [])],
			  Line = [integer_to_list(Id), " ",
				  [[integer_to_list(L), " "] || L <- Clause], "0 ",
				  [[integer_to_list(H), " "] || H <- Hints, H =/= skip],
				  "0\n"],
			  {Line, Learnt#{ lists:sort(Clause) => Id, last => Id }}
		  end;
	     ({_S, d, Clause}, Learnt) ->
		  case maps:find(lists:sort(Clause), Learnt) of
		      {ok, Id} ->
			  Last = maps:get(last, Learnt, N),
			  {[integer_to_list(Last), " d ", integer_to_list(Id), " 0\n"],
			   maps:remove(lists:sort(Clause), Learnt)};
		      error ->
			  {[], Learnt}
		  end
	  end, #{}, varp_proof:steps(P)),
    ok = file:write_file(Base ++ ".lrat", Lines),
    {ok, N, length([L || L <- Lines, L =/= []])}.

hint({learnt, S}, N) -> N + S;
hint({original, Id}, _N) when is_integer(Id) -> Id;
hint(_, _) -> skip.

%% ------------------------------------------------------------------
%% A checker: unit propagation along the hints, nothing else
%% ------------------------------------------------------------------

%% ok | {error, Reason}
check(CnfFile, LratFile) ->
    {ok, CnfBin} = file:read_file(CnfFile),
    {ok, LratBin} = file:read_file(LratFile),
    Clauses = read_cnf(CnfBin),
    check_lines(string:split(LratBin, "\n", all), Clauses, 1, false).

read_cnf(Bin) ->
    Lines = [L || L <- string:split(Bin, "\n", all),
		  L =/= <<>>, binary:first(L) =/= $c, binary:first(L) =/= $p],
    {M, _} = lists:foldl(fun(L, {Acc, Id}) ->
				 Lits = ints(L) -- [0],
				 {Acc#{ Id => Lits }, Id + 1}
			 end, {#{}, 1}, Lines),
    M.

ints(Line) ->
    [binary_to_integer(T) || T <- string:lexemes(Line, " \t\r"), T =/= <<>>].

check_lines([], _Clauses, _Ln, Empty) ->
    case Empty of
	true -> ok;
	false -> {error, no_empty_clause}
    end;
check_lines([<<>>|Ls], Clauses, Ln, Empty) ->
    check_lines(Ls, Clauses, Ln + 1, Empty);
check_lines([L|Ls], Clauses, Ln, Empty) ->
    case string:lexemes(L, " \t\r") of
	[_Id, <<"d">> | Rest] ->
	    Ids = [binary_to_integer(T) || T <- Rest] -- [0],
	    check_lines(Ls, maps:without(Ids, Clauses), Ln + 1, Empty);
	_ ->
	    [Id | Rest] = ints(L),
	    {Lits, [0 | Rest1]} = lists:splitwith(fun(X) -> X =/= 0 end, Rest),
	    Hints = Rest1 -- [0],
	    Assign = maps:from_list([{abs(X), X < 0} || X <- Lits]),
	    case propagate(Hints, Clauses, Assign) of
		conflict ->
		    check_lines(Ls, Clauses#{ Id => Lits }, Ln + 1,
				Empty orelse Lits =:= []);
		{error, Why} ->
		    {error, {line, Ln, Id, Why}}
	    end
    end.

%% a hint must be unit (then its literal is assigned) or falsified
propagate([], _Clauses, _Assign) ->
    {error, no_conflict};
propagate([H|Hs], Clauses, Assign) ->
    case maps:find(H, Clauses) of
	error -> {error, {unknown_hint, H}};
	{ok, Lits} ->
	    case classify(Lits, Assign, undefined) of
		conflict -> conflict;
		{unit, L} -> propagate(Hs, Clauses, Assign#{ abs(L) => L > 0 });
		satisfied -> {error, {hint_satisfied, H}};
		open -> {error, {hint_not_unit, H}}
	    end
    end.

%% value of a literal under Assign: var => true means the variable is true
classify([L|Ls], Assign, Unit) ->
    case maps:find(abs(L), Assign) of
	{ok, V} when (V andalso L > 0) orelse (not V andalso L < 0) -> satisfied;
	{ok, _} -> classify(Ls, Assign, Unit);
	error when Unit =:= undefined -> classify(Ls, Assign, L);
	error -> open
    end;
classify([], _Assign, undefined) -> conflict;
classify([], _Assign, L) -> {unit, L}.
