%%% bmcgen: synthetic transition systems for bmc
%%%
%%%   erl -pa synth -pa ebin
%%%   > bmcgen:write("m.varp", #{ seed => 1, spine => 6, hard => 1 }).
%%%   $ varp bmc m.varp
%%%
%%%   bmcgen:main(["gen", "m.varp", "seed=1", "spine=6", "hard=1"])
%%%   bmcgen:main(["suite", "dir"])      the default suite, one file each
%%%   bmcgen:main(["run", "dir"])        run every file, compare with expected
%%%
%%% A machine is a graph over a state register st and a step counter c.
%%% From the initial state 0 a spine of `spine' transitions leads to the
%%% goal state; loops hang off spine states, islands are groups of
%%% states nothing reachable leads to but that lead to the goal; some
%%% transitions carry a guard on free inputs u, v that is easy (u == K)
%%% or hard (factor a composite); a potential transition is a shortcut
%%% from a spine state straight to the goal guarded by factoring a
%%% prime: it looks like a shorter path to the goal and can never be
%%% taken, so bmc has to refute it at every bound below the spine.  A
%%% trap is the other way round: an easy step off the spine into a
%%% chain of states whose only way out is an edge to the goal with a
%%% hard guard (a shorter path to the goal, but it has to be factored)
%%% or a potential one (a reachable dead end that looks open, to be
%%% refuted at every bound and in every induction step).  The
%%% property is `reach goal' or `invariant st != goal'; the comment at
%%% the top of the file says what bmc should answer and at which k
%%% (with --k-max 20), so a run can be checked.
-module(bmcgen).
-export([main/1, write/2, generate/1, suite/0, expected/1]).

-define(DEFAULT,
	#{ seed => 1,        %% random seed
	   spine => 5,       %% transitions from init to goal
	   loops => 1,       %% loops hanging off spine states
	   loop_len => 3,    %% states per loop
	   islands => 1,     %% unreachable groups that lead to the goal
	   island_size => 3, %% states per island
	   island_cycle => true, %% an island has a cycle that counts c up:
			     %% long simple paths, k-induction needs k past them
	   easy => 0,        %% spine transitions with an easy guard (u == K)
	   hard => 0,        %% spine transitions guarded by factoring a composite
	   potential => 0,   %% shortcuts spine -> goal guarded by factoring a prime
	   traps => 0,       %% easy to enter off the spine, the exit to the goal guarded
	   trap_size => 2,   %% states in a trap
	   trap_exit => potential, %% hard (a composite: a real shorter path) | potential (a prime: none)
	   width => 8,       %% bits of u and v
	   cwidth => 0,      %% bits of the counter c (0: what the spine needs)
	   counter => true,  %% the goal also asks c == spine
	   property => reach %% reach | invariant
	 }).

%%--------------------------------------------------------------------
%% command line
%%--------------------------------------------------------------------

main(["gen", File | KVs]) ->
    write(File, options(KVs)),
    io:format("~s: ~s\n", [File, expected(options(KVs))]);
main(["suite", Dir]) ->
    ok = filelib:ensure_dir(filename:join(Dir, "x")),
    [begin
	 File = filename:join(Dir, Name ++ ".varp"),
	 write(File, Opts),
	 io:format("~-28s ~s\n", [Name, expected(Opts)])
     end || {Name, Opts} <- suite()];
main(["run", Dir]) ->
    run_dir(Dir);
main(_) ->
    io:format("usage: bmcgen gen <file> [key=value ...] | suite <dir> | run <dir>\n"
	      "keys: ~s\n", [lists:join(" ", [atom_to_list(K) || K <- maps:keys(?DEFAULT)])]).

options(KVs) ->
    lists:foldl(fun(KV, Acc) ->
			[K, V] = string:split(KV, "="),
			Key = list_to_atom(K),
			maps:is_key(Key, ?DEFAULT) orelse error({unknown_key, Key}),
			Acc#{ Key => value(Key, V) }
		end, ?DEFAULT, KVs).

value(property, V) -> list_to_atom(V);
value(cwidth, V) -> list_to_integer(V);
value(trap_exit, V) -> list_to_atom(V);
value(island_cycle, V) -> list_to_atom(V);
value(counter, V) -> list_to_atom(V);
value(_, V) -> list_to_integer(V).

%%--------------------------------------------------------------------
%% the default suite: small enough to run on a laptop, one knob each
%%--------------------------------------------------------------------

suite() ->
    D = maps:merge(?DEFAULT, #{ loops => 0, islands => 0 }),
    [{"plain_reach",        D#{ spine => 6 }},
     {"plain_invariant",    D#{ spine => 6, property => invariant }},
     {"loops",              D#{ spine => 6, loops => 2, loop_len => 4 }},
     {"long_spine",         D#{ spine => 14 }},
     {"easy_guards",        D#{ spine => 6, easy => 6 }},
     {"hard_guard",         D#{ spine => 4, hard => 1, width => 10 }},
     {"hard_guards",        D#{ spine => 6, hard => 3, width => 8 }},
     {"potential",          D#{ spine => 5, potential => 2, width => 10 }},
     {"potential_wide",     D#{ spine => 4, potential => 1, width => 16 }},
     {"hard_wide",          D#{ spine => 4, hard => 1, width => 18 }},
     {"island_reach",       D#{ spine => 6, islands => 2 }},
     {"island_inductive",   D#{ spine => 4, islands => 1, island_cycle => false,
			        property => invariant }},
     {"island_cycle",       D#{ spine => 4, islands => 1, island_cycle => true,
			        property => invariant }},
     {"trap_hard",          D#{ spine => 8, traps => 1, trap_size => 2, trap_exit => hard, width => 12 }},
     {"trap_dead_end",      D#{ spine => 6, traps => 2, trap_size => 2, width => 12 }},
     {"trap_invariant",     D#{ spine => 0, traps => 1, trap_size => 3, width => 12,
			        property => invariant }},
     {"trap_invariant_wide", D#{ spine => 0, traps => 1, trap_size => 3, width => 18,
			        property => invariant }},
     {"unreachable",        D#{ spine => 0, islands => 2, property => invariant }},
     {"unreachable_long",   D#{ spine => 0, islands => 1, cwidth => 4, property => invariant }},
     {"unreachable_plain",  D#{ spine => 0, islands => 1, island_cycle => false,
			        property => invariant }},
     {"mixed",              D#{ spine => 8, loops => 2, islands => 1, easy => 3,
			        hard => 1, potential => 2, width => 9 }}].

%%--------------------------------------------------------------------
%% the graph
%%--------------------------------------------------------------------

%% a machine: states 0..N-1 (0 init, Goal the goal), transitions
%% {From, To, Guard, Role}; Role is spine | loop | island
-record(m, { opts, n, goal, trans = [], width }).

generate(Opts0) ->
    Opts = maps:merge(?DEFAULT, Opts0),
    rand:seed(exsss, {maps:get(seed, Opts), 17, 29}),
    Spine = maps:get(spine, Opts),
    %% the spine: 0 -> 1 -> ... -> Spine (the goal); spine 0 makes 0 the goal
    %% of nothing reachable: the goal is then a fresh state
    Goal = case Spine of 0 -> 1; _ -> Spine end,
    N0 = Goal + 1,
    M0 = #m{ opts = Opts, n = N0, goal = Goal, width = maps:get(width, Opts) },
    SpineTs = [{S, S+1, none, spine} || S <- lists:seq(0, Spine-1)],
    M1 = M0#m{ trans = SpineTs },
    M2 = add_loops(M1, maps:get(loops, Opts), maps:get(loop_len, Opts)),
    M3 = add_islands(M2, maps:get(islands, Opts), maps:get(island_size, Opts),
		     maps:get(island_cycle, Opts)),
    M4 = guards(M3, spine, easy, maps:get(easy, Opts)),
    M5 = guards(M4, spine, hard, maps:get(hard, Opts)),
    M6 = shortcuts(M5, maps:get(potential, Opts)),
    traps(M6, maps:get(traps, Opts), maps:get(trap_size, Opts), maps:get(trap_exit, Opts)).

%% a trap: from a spine state (0 when there is no spine) a chain of
%% Size fresh states, easy to walk, and from its last state an edge to
%% the goal guarded by factoring: a composite (hard, a real path) or a
%% prime (potential, no path).  The entry is at a random spine state
%% in the lower half, so that a hard exit is a shorter path to the goal
%% when the spine is long enough
traps(M, 0, _Size, _Exit) -> M;
traps(M = #m{ n = N, trans = Ts, goal = Goal, opts = Opts }, K, Size, Exit) ->
    At = case maps:get(spine, Opts) of
	     0 -> 0;
	     Spine -> rand:uniform(max(1, Spine div 2)) - 1
	 end,
    States = lists:seq(N, N + Size - 1),
    Chain = [{A, B, none, trap} || {A, B} <- pairs([At | States])],
    G = guard(Exit, M#m.width),
    Out = {lists:last(States), Goal, G, trap_exit},
    traps(M#m{ n = N + Size, trans = Ts ++ Chain ++ [Out] }, K - 1, Size, Exit).

%% a potential transition: from a spine state (not the last) straight
%% to the goal, guarded by a prime, so it can never be taken; one per
%% spine state at most
shortcuts(M, 0) -> M;
shortcuts(M = #m{ trans = Ts, goal = Goal, opts = Opts }, K) ->
    Spine = maps:get(spine, Opts),
    Taken = [F || {F, T, _, shortcut} <- Ts, T =:= Goal],
    Free = [S || S <- lists:seq(0, Spine - 2)] -- Taken,
    case Free of
	[] -> M;
	_ ->
	    From = lists:nth(rand:uniform(length(Free)), Free),
	    G = guard(potential, M#m.width),
	    shortcuts(M#m{ trans = Ts ++ [{From, Goal, G, shortcut}] }, K - 1)
    end.

%% a loop of Len fresh states from and back to a spine state
add_loops(M, 0, _Len) -> M;
add_loops(M = #m{ n = N, trans = Ts, goal = Goal }, K, Len) ->
    Spine = maps:get(spine, M#m.opts),
    At = case Spine of 0 -> 0; _ -> rand:uniform(Spine) - 1 end,
    States = lists:seq(N, N + Len - 1),
    Path = [At | States] ++ [At],
    New = [{A, B, none, loop} || {A, B} <- pairs(Path), B =/= Goal],
    add_loops(M#m{ n = N + Len, trans = Ts ++ New }, K - 1, Len).

%% an island: Size fresh states in a chain, the last one leads to the
%% goal; with a cycle the last one also leads back to the first
add_islands(M, 0, _Size, _Cycle) -> M;
add_islands(M = #m{ n = N, trans = Ts, goal = Goal }, K, Size, Cycle) ->
    States = lists:seq(N, N + Size - 1),
    Chain = [{A, B, none, island} || {A, B} <- pairs(States)],
    Last = lists:last(States),
    ToGoal = [{Last, Goal, none, island}],
    Back = case Cycle of
	       true -> [{Last, hd(States), none, island}];
	       false -> []
	   end,
    add_islands(M#m{ n = N + Size, trans = Ts ++ Chain ++ ToGoal ++ Back },
		K - 1, Size, Cycle).

%% put Count guards of a kind on transitions of a role (spine, or the
%% others), picked at random among those still unguarded
guards(M, _Role, _Kind, 0) -> M;
guards(M = #m{ trans = Ts }, Role, Kind, Count) ->
    Free = [T || T = {_, _, none, R} <- Ts,
		 (Role =:= spine andalso R =:= spine) orelse
		 (Role =:= other andalso R =/= spine)],
    case Free of
	[] -> M;
	_ ->
	    Pick = lists:nth(rand:uniform(length(Free)), Free),
	    {F, T, none, R} = Pick,
	    G = guard(Kind, M#m.width),
	    guards(M#m{ trans = replace(Pick, {F, T, G, R}, Ts) }, Role, Kind, Count - 1)
    end.

replace(Old, New, [Old | Ts]) -> [New | Ts];
replace(Old, New, [T | Ts]) -> [T | replace(Old, New, Ts)];
replace(_Old, _New, []) -> [].

%% easy: u == K.  hard: u * v == C for a composite C with two factors
%% that fit the width, both > 1, so the search has to factor.
%% potential: the same with a prime, unsatisfiable, so the transition
%% can never be taken but looks open until that is proved.
guard(easy, W) ->
    {easy, rand:uniform(1 bsl W) - 1};
guard(hard, W) ->
    A = 2 + rand:uniform((1 bsl (W - 1)) - 2),
    B = 2 + rand:uniform((1 bsl (W - 1)) - 2),
    {hard, A * B};
guard(potential, W) ->
    {potential, prime_in(1 bsl (W - 1), 1 bsl W)}.

prime_in(Lo, Hi) ->
    P = Lo + rand:uniform(Hi - Lo) - 1,
    case is_prime(P) of
	true -> P;
	false -> prime_in(Lo, Hi)
    end.

is_prime(N) when N < 2 -> false;
is_prime(N) -> is_prime(N, 2).
is_prime(N, D) when D * D > N -> true;
is_prime(N, D) when N rem D =:= 0 -> false;
is_prime(N, D) -> is_prime(N, D + 1).

pairs([A, B | T]) -> [{A, B} | pairs([B | T])];
pairs(_) -> [].

%%--------------------------------------------------------------------
%% what bmc should answer
%%--------------------------------------------------------------------

%% reach: the goal is at depth spine (loops and shortcuts do not
%% shorten it), so a counterexample at k = spine; spine 0 means
%% unreachable, no model up to k-max.  invariant st != goal: the same
%% trace, or proved by k-induction when nothing reachable leads to the
%% goal.  The induction step is over simple paths (distinct states),
%% so an island is proved once k passes its longest simple path: the
%% island states themselves, times the counter values a cycle that
%% counts c up can run through.  Past k-max that is UNKNOWN.
-define(KMAX, 20).

expected(Opts0) ->
    Opts = maps:merge(?DEFAULT, Opts0),
    %% a trap with a hard exit is a path of its own; the generator is
    %% replayed to see where the traps were put (same seed, same graph)
    Depth = shortest(generate(Opts)),
    case {maps:get(property, Opts), Depth} of
	{reach, none} -> "unreachable: no model up to k-max";
	{reach, _} -> io_lib:format("counterexample at k=~w", [Depth]);
	{invariant, none} ->
	    Path = island_path(Opts),
	    if Path > ?KMAX ->
		    io_lib:format("UNKNOWN at k-max (island simple paths of ~w)", [Path]);
	       Path =:= 0 ->
		    "proved by induction (small k)";
	       true ->
		    io_lib:format("proved by induction (k about ~w)", [Path])
	    end;
	{invariant, _} -> io_lib:format("counterexample at k=~w", [Depth])
    end.

%% the shortest path from 0 to the goal over the edges that can be
%% taken (every guard but a prime), by breadth first search; none when
%% there is no such path.  Loops and islands never shorten it, a trap
%% with a hard exit may.
shortest(#m{ goal = Goal, trans = Ts }) ->
    Edges = [{F, T} || {F, T, G, _} <- Ts, not potential(G)],
    bfs([0], #{ 0 => 0 }, Edges, Goal).

potential({potential, _}) -> true;
potential(_) -> false.

bfs([], _Seen, _Edges, _Goal) -> none;
bfs([S | Queue], Seen, Edges, Goal) ->
    D = maps:get(S, Seen),
    case S =:= Goal of
	true -> D;
	false ->
	    Next = [T || {F, T} <- Edges, F =:= S, not maps:is_key(T, Seen)],
	    Seen1 = lists:foldl(fun(T, Acc) -> Acc#{ T => D + 1 } end, Seen, Next),
	    bfs(Queue ++ Next, Seen1, Edges, Goal)
    end.

%% the longest simple path inside an island, roughly: the chain, or
%% with a cycle the chain for every counter value the cycle can count
island_path(Opts) ->
    case maps:get(islands, Opts) of
	0 -> 0;
	_ ->
	    Size = maps:get(island_size, Opts),
	    case maps:get(island_cycle, Opts) of
		false -> Size;
		true -> Size * (1 bsl cwidth(Opts))
	    end
    end.

cwidth(Opts) ->
    case maps:get(cwidth, Opts) of
	0 -> max(1, bits(max(1, maps:get(spine, Opts)) + 1));
	W -> W
    end.

%%--------------------------------------------------------------------
%% the file
%%--------------------------------------------------------------------

write(File, Opts) ->
    ok = file:write_file(File, text(Opts)).

text(Opts0) ->
    Opts = maps:merge(?DEFAULT, Opts0),
    M = generate(Opts),
    #m{ n = N, goal = Goal, trans = Ts, width = W } = M,
    SW = max(1, bits(N - 1)),
    CW = cwidth(Opts),
    Spine = maps:get(spine, Opts),
    Counter = maps:get(counter, Opts) andalso Spine > 0,
    put(spine, Spine),  %% a shortcut sets c as if the spine had been walked
    Steps = [step(T, Counter) || T <- Ts],
    Goal_ = case Counter of
		true -> io_lib:format("st == ~w && c == ~w", [Goal, Spine]);
		false -> io_lib:format("st == ~w", [Goal])
	    end,
    Prop = case maps:get(property, Opts) of
	       reach -> ["    reach ", Goal_, ";\n"];
	       invariant -> ["    invariant !(", Goal_, ");\n"]
	   end,
    [io_lib:format("// bmcgen: ~s\n", [opts_text(Opts)]),
     io_lib:format("// expected: ~s\n", [expected(Opts)]),
     io_lib:format("// states ~w (0 init, ~w goal), transitions ~w\n", [N, Goal, length(Ts)]),
     "//   ", lists:join("\n//   ", [trans_text(T) || T <- Ts]), "\n",
     "//\n//     varp bmc <this file>\n//\n",
     "system synth {\n",
     io_lib:format("    state st:~w, c:~w;\n", [SW, CW]),
     io_lib:format("    input u:~w, v:~w;\n", [W, W]),
     "    init st == 0 && c == 0;\n",
     "    next\n        ", lists:join(" ||\n        ", Steps), ";\n",
     Prop,
     "}\n"].

%% one transition as a disjunct of next: the state, the guard and the
%% counter; the counter counts spine steps, so the goal's c == spine
%% is a length check and a loop costs nothing; the back edge of an
%% island cycle counts too, so every lap is a new state (long simple
%% paths for the induction step, up to the counter's width)
step({F, T, G, Role}, Counter) ->
    C = case {Counter, Role} of
	    {false, _} -> "";
	    {true, spine} -> " && 'c == c + 1";
	    {true, island} when T < F -> " && 'c == c + 1";
	    {true, shortcut} -> io_lib:format(" && 'c == ~w", [get(spine)]);
	    {true, trap_exit} -> io_lib:format(" && 'c == ~w", [get(spine)]);
	    {true, _} -> " && 'c == c"
	end,
    ["(st == ", integer_to_list(F), " && 'st == ", integer_to_list(T),
     guard_text(G), C, ")"].

guard_text(none) -> "";
guard_text({easy, K}) -> io_lib:format(" && u == ~w", [K]);
guard_text({hard, C}) -> io_lib:format(" && u * v == ~w && u > 1 && v > 1", [C]);
guard_text({potential, P}) -> io_lib:format(" && u * v == ~w && u > 1 && v > 1", [P]).

trans_text({F, T, G, Role}) ->
    io_lib:format("~w -> ~w  ~w~s", [F, T, Role,
				     case G of
					 none -> "";
					 {K, V} -> io_lib:format("  ~w ~w", [K, V])
				     end]).

opts_text(Opts) ->
    lists:join(" ", [io_lib:format("~w=~w", [K, V]) || {K, V} <- lists:sort(maps:to_list(Opts))]).

bits(0) -> 1;
bits(N) -> bits(N, 0).
bits(0, B) -> B;
bits(N, B) -> bits(N bsr 1, B + 1).

%%--------------------------------------------------------------------
%% run a directory of generated files through varp bmc and compare
%%--------------------------------------------------------------------

run_dir(Dir) ->
    Files = lists:sort(filelib:wildcard(filename:join(Dir, "*.varp"))),
    [run_file(F) || F <- Files],
    ok.

run_file(File) ->
    {ok, Bin} = file:read_file(File),
    Expected = case re:run(Bin, "// expected: ([^\n]*)", [{capture, all_but_first, list}]) of
		   {match, [E]} -> E;
		   nomatch -> "?"
	       end,
    Induction = case string:find(Expected, "induction") =/= nomatch orelse
		    string:find(Expected, "UNKNOWN") =/= nomatch of
		    true -> " --induction true";
		    false -> ""
		end,
    %% a VM of its own per file: a timeout or a crash stays there
    Ebin = filename:dirname(code:which(varp)),
    Cmd = io_lib:format("erl -noshell -pa ~s -eval 'varp:main([\"--timeout\",\"60\","
			"\"bmc\",\"--k-max\",\"20\"~s,\"~s\"]), halt().' 2>&1",
			[Ebin, [io_lib:format(",\"~s\"", [A]) || A <- string:lexemes(Induction, " ")], File]),
    T0 = erlang:monotonic_time(millisecond),
    Out = os:cmd(lists:flatten(Cmd)),
    Ms = erlang:monotonic_time(millisecond) - T0,
    Got = case re:run(Out, "bmc: (counterexample at k=[0-9]+|proved by [0-9]+-induction)|% (UNKNOWN|TIMEOUT|0)",
		      [{capture, all, list}]) of
	      {match, [G | _]} -> G;
	      nomatch -> "? " ++ string:slice(string:trim(Out), 0, 60)
	  end,
    io:format("~-20s ~7.2fs  ~-30s expected: ~s\n",
	      [filename:basename(File, ".varp"), Ms / 1000, Got, Expected]).
