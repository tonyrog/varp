%%% varp_remote: a server in this VM, a client against it, the output
%%% and exit code of the local run
-module(varp_remote_tests).
-include_lib("eunit/include/eunit.hrl").

remote_test_() ->
    {setup,
     fun() ->
	     {ok, _} = application:ensure_all_started(varp),
	     Port = free_port(),
	     Self = self(),
	     Pid = spawn(fun() ->
				 Self ! {serving, self()},
				 varp_remote:server(Port)
			 end),
	     receive {serving, Pid} -> ok end,
	     wait_for(Port, 50),
	     {Port, Pid}
     end,
     fun({_Port, Pid}) -> Pid ! stop end,
     fun({Port, _}) ->
	     HP = "localhost:" ++ integer_to_list(Port),
	     File = filename:join(varp_tc:formula_dir("varp"), "die_hard_system.varp"),
	     Args = ["bmc", "--k-max", "8", File],
	     [{"the same output and exit code as the local run",
	       fun() ->
		       {Local, LCode} = capture(fun() -> varp:run_args(Args) end),
		       {Remote, RCode} = capture(fun() -> varp_remote:client(HP, Args) end),
		       ?assertEqual(Local, Remote),
		       ?assertEqual(LCode, RCode),
		       ?assertNotEqual(nomatch, string:find(Remote, "counterexample at k=6"))
	       end},
	      {"a parse error comes back with the file's own name, exit code 1",
	       fun() ->
		       Bad = varp_tc:tmpfile("bad_remote.varp"),
		       ok = file:write_file(Bad, "declare X:4; X == 3 &&& X"),
		       {Out, Code} = capture(fun() -> varp_remote:client(HP, ["sat", Bad]) end),
		       ?assertEqual(1, Code),
		       ?assertNotEqual(nomatch, string:find(Out, filename:basename(Bad) ++ ":1:")),
		       ?assertEqual(nomatch, string:find(Out, "varp_run_"))
	       end},
	      {"a missing file is said here, nothing is sent",
	       fun() ->
		       {Out, Code} = capture(fun() -> varp_remote:client(HP, ["sat", "no_such.varp"]) end),
		       ?assertEqual(1, Code),
		       ?assertNotEqual(nomatch, string:find(Out, "Unable to read file no_such.varp"))
	       end},
	      {"no server: said, exit code 1",
	       fun() ->
		       {Out, Code} = capture(fun() -> varp_remote:client("localhost:1", ["sat", File]) end),
		       ?assertEqual(1, Code),
		       ?assertNotEqual(nomatch, string:find(Out, "cannot reach"))
	       end},
	      {"a config file saying server does not make the run a server",
	       fun() ->
		       Saved = application:get_env(varp, options),
		       application:set_env(varp, options, [{server, true}, {port, Port}]),
		       try
			   {Local, LCode} = capture(fun() -> varp:run_args(Args, #{ server => false }) end),
			   {Remote, RCode} = capture(fun() -> varp_remote:client(HP, Args) end),
			   ?assertEqual(Local, Remote),
			   ?assertEqual(LCode, RCode),
			   ?assertNotEqual(nomatch, string:find(Remote, "counterexample at k=6"))
		       after
			   case Saved of
			       undefined -> application:unset_env(varp, options);
			       {ok, V} -> application:set_env(varp, options, V)
			   end
		       end
	       end},
	      {"--server, --gui and --remote in a request are refused",
	       fun() ->
		       {Out, Code} = capture(fun() -> varp_remote:client(HP, ["--server", "sat", File]) end),
		       ?assertEqual(1, Code),
		       ?assertNotEqual(nomatch, string:find(Out, "--server has no meaning on a server"))
	       end},
	      {"--remote is taken out of the command line wherever it is",
	       fun() ->
		       ?assertEqual({"h:1", ["sat", "f"]}, varp_remote:take_remote(["sat", "--remote", "h:1", "f"])),
		       ?assertEqual({"h", ["sat", "f"]}, varp_remote:take_remote(["--remote=h", "sat", "f"])),
		       ?assertEqual({undefined, ["sat", "f"]}, varp_remote:take_remote(["sat", "f"]))
	       end}]
     end}.

%% output and return value of F, with F's io captured
capture(F) ->
    Self = self(),
    Pid = spawn(fun() ->
			Leader = spawn_link(fun() -> collect(Self, []) end),
			group_leader(Leader, self()),
			R = F(),
			Leader ! {done, self()},
			receive {output, Out} -> Self ! {result, Out, R} end
		end),
    receive {result, Out, R} -> {Out, R}
    after 60000 -> exit(Pid, kill), {"", timeout}
    end.

collect(Owner, Acc) ->
    receive
	{io_request, From, ReplyAs, {put_chars, Enc, Chars}} ->
	    From ! {io_reply, ReplyAs, ok},
	    collect(Owner, [unicode:characters_to_list(Chars, Enc) | Acc]);
	{io_request, From, ReplyAs, {put_chars, Enc, M, F, A}} ->
	    From ! {io_reply, ReplyAs, ok},
	    collect(Owner, [unicode:characters_to_list(apply(M, F, A), Enc) | Acc]);
	{io_request, From, ReplyAs, _} ->
	    From ! {io_reply, ReplyAs, {error, request}},
	    collect(Owner, Acc);
	{done, Pid} ->
	    Pid ! {output, lists:flatten(lists:reverse(Acc))}
    end.

free_port() ->
    {ok, S} = gen_tcp:listen(0, [{reuseaddr, true}]),
    {ok, Port} = inet:port(S),
    gen_tcp:close(S),
    Port.

wait_for(Port, N) when N > 0 ->
    case gen_tcp:connect("localhost", Port, [], 200) of
	{ok, S} -> gen_tcp:close(S);
	_ -> timer:sleep(100), wait_for(Port, N - 1)
    end;
wait_for(_, 0) ->
    error(no_server).
