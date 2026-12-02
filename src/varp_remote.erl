%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2026, Tony Rogvall
%%% @doc
%%%    Remote varp over REST (rester): `varp --server' takes runs from
%%%    `varp --remote host:port ...' clients.
%%%
%%%    The client sends what the command line was, less --remote, as
%%%    JSON: the arguments and the files among them, and prints what
%%%    the server prints.  The server runs the same `varp:run_args' as
%%%    the command line does, with the files in a directory of their
%%%    own, and streams the output back as it is written: a chunked
%%%    response of JSON lines, `{"out": "..."}' for output and
%%%    `{"exit": N, "files": {...}}' last with the exit code and the
%%%    files the run wrote (a proof, an output file), which the client
%%%    writes where it stands.  Authentication and limits belong to
%%%    the proxy in front of the server.
%%%
%%%    POST /varp/run      {"args": [...], "files": {"name": {"data": base64}}}
%%%    GET  /varp          the server's version, a liveness check
%%% @end
%%% Created :  2 Dec 2026 by Tony Rogvall <tony@rogvall.se>

-module(varp_remote).

-export([server/1, client/2, take_remote/1]).
%% rester_http_server callbacks
-export([init/2, info/3, close/2, error/3, http_request/4]).

-include("rester/include/rester_http.hrl").
-include("rester/include/rester_url.hrl").

-define(DEFAULT_PORT, 4242).
-define(RUN_PATH, "/varp/run").
%% what a run on the server never is, whatever the config file says
-define(LOCAL_OPTIONS, #{ server => false, gui => false }).

%% ------------------------------------------------------------------
%% The option on the command line: --remote host[:port] or
%% --remote=host[:port], taken out before the rest is parsed, since
%% the rest is what the server gets
%% ------------------------------------------------------------------
take_remote(Args) ->
    take_remote(Args, []).

take_remote(["--remote", HostPort | As], Acc) ->
    {HostPort, lists:reverse(Acc, As)};
take_remote(["--remote=" ++ HostPort | As], Acc) ->
    {HostPort, lists:reverse(Acc, As)};
take_remote([A | As], Acc) ->
    take_remote(As, [A | Acc]);
take_remote([], Acc) ->
    {undefined, lists:reverse(Acc)}.

%% ------------------------------------------------------------------
%% Server
%% ------------------------------------------------------------------

%% serve on Port until stopped; every connection is a session process
%% of its own, so runs are concurrent
server(Port) ->
    ensure_rester(),
    case rester_http_server:start(Port, [{request_module, ?MODULE},
					 {access, []}]) of
	{ok, _Pid} ->
	    io:format("varp: serving on port ~w\n", [Port]),
	    receive stop -> 0 end;
	{error, Reason} ->
	    io:format("varp: cannot serve on port ~w: ~p\n", [Port, Reason]),
	    1
    end.

init(_Socket, _Options) ->
    {ok, #{}}.

info(_Socket, _Info, State) ->
    {ok, State}.

close(_Socket, State) ->
    {ok, State}.

error(_Socket, _Error, State) ->
    {stop, normal, State}.

http_request(Socket, Request, Body, State) ->
    Path = case Request#http_request.uri of
	       #url{ path = P } -> P;
	       P when is_list(P) -> P
	   end,
    case {Request#http_request.method, Path} of
	{'POST', ?RUN_PATH} ->
	    run(Socket, Request, Body);
	{'GET', "/varp" ++ _} ->
	    respond(Socket, Request, 200, "OK",
		    ["varp ", version(), " (", erlang:system_info(otp_release),
		     ")\n"]);
	{_, _} ->
	    respond(Socket, Request, 404, "Not Found", "no such resource\n")
    end,
    {ok, State}.

respond(Socket, Request, Status, Phrase, Body) ->
    rester_http_server:response_r(Socket, Request, Status, Phrase,
				  iolist_to_binary(Body),
				  [{content_type, "text/plain"}]).

version() ->
    case application:get_key(varp, vsn) of
	{ok, Vsn} -> Vsn;
	_ -> "?"
    end.

%% a run: the request decoded, the files written, the arguments
%% pointed at them, then varp:run_args in a process whose group leader
%% is this session, which turns its output into chunks
run(Socket, Request, Body) ->
    case decode(Body) of
	{ok, Args, Files} ->
	    case local_args(Args) of
		[A | _] ->
		    respond(Socket, Request, 400, "Bad Request",
			    io_lib:format("~s has no meaning on a server\n", [A]));
		[] ->
		    run_(Socket, Request, Args, Files)
	    end;
	{error, Reason} ->
	    respond(Socket, Request, 400, "Bad Request",
		    io_lib:format("bad request: ~p\n", [Reason]))
    end.

run_(Socket, Request, Args, Files) ->
    Dir = run_dir(),
    ok = file:make_dir(Dir),
    try
	{Args0, Written} = place_files(Args, Files, Dir),
	%% what the run writes (a proof) goes to Dir and comes back
	Args1 = case lists:any(fun(A) -> lists:prefix("--outdir", A) end, Args0) of
		    true -> Args0;
		    false -> ["--outdir", Dir | Args0]
		end,
	rester_http_server:response_r(
	  Socket, Request, 200, "OK", "",
	  [{transfer_encoding, "chunked"},
	   {content_type, "application/x-ndjson"}]),
	Session = self(),
	{Worker, Ref} =
	    spawn_monitor(
	      fun() ->
		      group_leader(Session, self()),
		      %% the config file of this VM may say server
		      %% and port: that is this server, not the run
		      exit({done, varp:run_args(Args1, ?LOCAL_OPTIONS)})
	      end),
	%% the socket speaks up when the client goes, which ends the run
	rester_socket:setopts(Socket, [{active, once}]),
	Code = relay(Socket, Worker, Ref, Dir ++ "/"),
	rester_socket:setopts(Socket, [{active, false}]),
	Out = output_files(Dir, Written),
	send_event(Socket, #{ exit => Code, files => Out }),
	rester_http:send_chunk_end(Socket, [])
    after
	remove_dir(Dir)
    end.

%% arguments that belong to the machine the command is typed on: a
%% server, a gui (which halts the VM when closed) or another remote
local_args(Args) ->
    [A || A <- Args, lists:any(fun(P) -> lists:prefix(P, A) end,
			       ["--server", "--port", "--gui", "--remote"])].

decode(Body) ->
    try json:decode(iolist_to_binary(Body)) of
	#{ <<"args">> := Args } = M when is_list(Args) ->
	    Files = maps:get(<<"files">>, M, #{}),
	    {ok, [unicode:characters_to_list(A) || A <- Args, is_binary(A)],
	     Files};
	_ ->
	    {error, no_args}
    catch
	error:Reason -> {error, Reason}
    end.

run_dir() ->
    Base = case os:getenv("TMPDIR") of
	       false -> "/tmp";
	       T -> T
	   end,
    filename:join(Base, "varp_run_" ++ integer_to_list(erlang:unique_integer([positive]))
		  ++ "_" ++ os:getpid()).

%% the files into Dir under their base names (made unique), and every
%% argument that names one of them pointed at its copy
place_files(Args, Files, Dir) ->
    {Map, Written} =
	maps:fold(
	  fun(Name, #{ <<"data">> := B64 }, {M, W}) ->
		  Base = unique_name(filename:basename(unicode:characters_to_list(Name)), W),
		  Path = filename:join(Dir, Base),
		  ok = file:write_file(Path, base64:decode(B64)),
		  {M#{ unicode:characters_to_list(Name) => Path }, [Base | W]};
	     (_, _, Acc) ->
		  Acc
	  end, {#{}, []}, Files),
    {[maps:get(A, Map, A) || A <- Args], Written}.

unique_name(Base, Written) ->
    case lists:member(Base, Written) of
	false -> Base;
	true -> unique_name(Base ++ "_", Written)
    end.

%% the worker's output as events until it is done, the run directory
%% taken out of file names in it (the client knows its files by their
%% own names); a worker that crashes is said and counted as exit code 1
relay(Socket, Worker, Ref, Prefix) ->
    receive
	{io_request, From, ReplyAs, Req} ->
	    case io_request(Req) of
		{output, Bin0, Reply} ->
		    Bin = binary:replace(Bin0, unicode:characters_to_binary(Prefix),
					 <<>>, [global]),
		    case send_event(Socket, #{ out => Bin }) of
			ok -> ok;
			{error, _} -> exit(Worker, kill)   %% the client is gone
		    end,
		    From ! {io_reply, ReplyAs, Reply};
		{reply, Reply} ->
		    From ! {io_reply, ReplyAs, Reply}
	    end,
	    relay(Socket, Worker, Ref, Prefix);
	{'DOWN', Ref, process, Worker, {done, Code}} when is_integer(Code) ->
	    Code;
	{'DOWN', Ref, process, Worker, killed} ->
	    1;
	{Closed, _} when Closed =:= tcp_closed; Closed =:= ssl_closed ->
	    exit(Worker, kill),                    %% the client is gone
	    relay(Socket, Worker, Ref, Prefix);
	{Error, _, _} when Error =:= tcp_error; Error =:= ssl_error ->
	    exit(Worker, kill),
	    relay(Socket, Worker, Ref, Prefix);
	{Data, _, _} when Data =:= tcp; Data =:= ssl; Data =:= http ->
	    rester_socket:setopts(Socket, [{active, once}]),  %% not listening
	    relay(Socket, Worker, Ref, Prefix);
	{'DOWN', Ref, process, Worker, Reason} ->
	    send_event(Socket, #{ out => unicode:characters_to_binary(
					   io_lib:format("varp: the run crashed: ~p\n", [Reason])) }),
	    1
    end.

%% the io protocol: output is collected, input is at its end
io_request({put_chars, Enc, Chars}) ->
    {output, to_utf8(Chars, Enc), ok};
io_request({put_chars, Enc, M, F, A}) ->
    try apply(M, F, A) of
	Chars -> {output, to_utf8(Chars, Enc), ok}
    catch
	_:_ -> {reply, {error, F}}
    end;
io_request({put_chars, Chars}) ->
    {output, to_utf8(Chars, latin1), ok};
io_request({put_chars, M, F, A}) ->
    io_request({put_chars, latin1, M, F, A});
io_request({requests, Reqs}) ->
    lists:foldl(fun(R, {output, Acc, _}) ->
			case io_request(R) of
			    {output, Bin, Reply} -> {output, <<Acc/binary, Bin/binary>>, Reply};
			    {reply, Reply} -> {output, Acc, Reply}
			end;
		   (R, {reply, _}) ->
			io_request(R)
		end, {reply, ok}, Reqs);
io_request({get_line, _Prompt}) -> {reply, eof};
io_request({get_line, _Enc, _Prompt}) -> {reply, eof};
io_request({get_chars, _Prompt, _N}) -> {reply, eof};
io_request({get_chars, _Enc, _Prompt, _N}) -> {reply, eof};
io_request({get_until, _Prompt, _M, _F, _As}) -> {reply, eof};
io_request({get_until, _Enc, _Prompt, _M, _F, _As}) -> {reply, eof};
io_request(getopts) -> {reply, [{encoding, unicode}, {binary, false}]};
io_request({setopts, _}) -> {reply, ok};
io_request({get_geometry, _}) -> {reply, {error, enotsup}};
io_request(_) -> {reply, {error, request}}.

to_utf8(Chars, Enc) ->
    case unicode:characters_to_binary(Chars, Enc, utf8) of
	Bin when is_binary(Bin) -> Bin;
	_ -> iolist_to_binary(Chars)
    end.

%% the files the run wrote: what is in Dir now that was not sent
output_files(Dir, Written) ->
    case file:list_dir(Dir) of
	{ok, Names} ->
	    maps:from_list(
	      [{unicode:characters_to_binary(N),
		#{ data => base64:encode(element(2, file:read_file(filename:join(Dir, N)))) }}
	       || N <- Names, not lists:member(N, Written),
		  filelib:is_regular(filename:join(Dir, N))]);
	_ ->
	    #{}
    end.

remove_dir(Dir) ->
    case file:list_dir(Dir) of
	{ok, Names} ->
	    [file:delete(filename:join(Dir, N)) || N <- Names],
	    file:del_dir(Dir);
	_ ->
	    ok
    end.

send_event(Socket, Event) ->
    rester_http:send_chunk(Socket, <<(iolist_to_binary(json:encode(Event)))/binary, "\n">>).

%% ------------------------------------------------------------------
%% Client
%% ------------------------------------------------------------------

%% run Args on the server at HostPort: the files among the arguments
%% go along, the output comes back as it is written and is printed,
%% the files the run wrote land here; the exit code is the run's
client(HostPort, Args) ->
    ensure_rester(),
    {Host, Port} = host_port(HostPort),
    Files = varp:file_args(Args),
    case read_files(Files) of
	{ok, FileMap} ->
	    Body = json:encode(#{ args => [unicode:characters_to_binary(A) || A <- Args],
				  files => FileMap }),
	    %% io:format("Body = ~p\n", [iolist_to_binary(Body)]),
	    Url = "http://" ++ Host ++ ":" ++ integer_to_list(Port) ++ ?RUN_PATH,
	    Req = rester_http:make_request('POST', Url, {1,1},
					   [{'Content-Type', "application/json"}]),
	    case rester_http:open(Req, 10000) of
		{ok, S} ->
		    try request(S, Req, iolist_to_binary(Body))
		    after rester_socket:close(S)
		    end;
		{error, Reason} ->
		    io:format("varp: cannot reach ~s:~w: ~p\n", [Host, Port, Reason]),
		    1
	    end;
	{error, File, Reason} ->
	    io:format("Unable to read file ~s (~w)\n", [File, Reason]),
	    1
    end.

host_port(HostPort) ->
    case string:split(HostPort, ":", trailing) of
	[Host, PortS] ->
	    case string:to_integer(PortS) of
		{Port, ""} when Port > 0, Port < 65536 -> {Host, Port};
		_ -> {HostPort, ?DEFAULT_PORT}
	    end;
	[Host] ->
	    {Host, ?DEFAULT_PORT}
    end.

read_files(Files) ->
    read_files(Files, #{}).

read_files([F | Fs], Acc) ->
    case file:read_file(F) of
	{ok, Bin} ->
	    read_files(Fs, Acc#{ unicode:characters_to_binary(F) =>
				     #{ data => base64:encode(Bin) } });
	{error, Reason} ->
	    {error, F, Reason}
    end;
read_files([], Acc) ->
    {ok, Acc}.

request(S, Req, Body) ->
    case rester_http:send(S, Req, Body, false) of
	ok ->
	    case rester_http:recv_response(S, infinity) of
		{ok, #http_response{ status = 200 } = Resp} ->
		    case rester_http:recv_body(S, Resp, fun event/2, {<<>>, 1}, infinity) of
			{ok, {Rest, Code}} ->
			    {_, Code1} = event(<<"\n">>, {Rest, Code}),   %% a last line without newline
			    Code1;
			{error, Reason} ->
			    io:format("varp: the connection failed: ~p\n", [Reason]),
			    1
		    end;
		{ok, #http_response{ status = Status, phrase = Phrase } = Resp} ->
		    {ok, Text} = rester_http:recv_body(S, Resp, infinity),
		    io:format("varp: server says ~w ~s: ~s", [Status, Phrase, Text]),
		    1;
		{error, Reason} ->
		    io:format("varp: no answer: ~p\n", [Reason]),
		    1
	    end;
	{error, Reason} ->
	    io:format("varp: cannot send: ~p\n", [Reason]),
	    1
    end.

%% a chunk of the stream: complete JSON lines are acted on, the tail
%% is kept for the next chunk
event(Data, {Buf, Code}) ->
    lines(<<Buf/binary, Data/binary>>, Code).

lines(Buf, Code) ->
    case binary:split(Buf, <<"\n">>) of
	[Line, Rest] ->
	    lines(Rest, line(Line, Code));
	[Rest] ->
	    {Rest, Code}
    end.

line(<<>>, Code) ->
    Code;
line(Line, Code) ->
    try json:decode(Line) of
	#{ <<"out">> := Out } ->
	    io:put_chars(Out),
	    Code;
	#{ <<"exit">> := Exit } = M ->
	    write_files(maps:get(<<"files">>, M, #{})),
	    Exit;
	_ ->
	    Code
    catch
	error:_ ->
	    io:format("varp: odd line from the server: ~s\n", [Line]),
	    Code
    end.

%% the files the run wrote, here, never over one that exists
write_files(Files) ->
    maps:foreach(
      fun(Name, #{ <<"data">> := B64 }) ->
	      File = filename:basename(unicode:characters_to_list(Name)),
	      case filelib:is_file(File) of
		  true ->
		      io:format("varp: ~s exists, the server's copy is not written\n", [File]);
		  false ->
		      file:write_file(File, base64:decode(B64))
	      end;
	 (_, _) ->
	      ok
      end, Files).

%% ------------------------------------------------------------------
%% rester on the path: as an application, or beside varp
%% ------------------------------------------------------------------
ensure_rester() ->
    case code:which(rester_http_server) of
	non_existing ->
	    Beside = filename:join([filename:dirname(code:lib_dir(varp)),
				    "rester", "ebin"]),
	    case filelib:is_dir(Beside) of
		true -> code:add_pathz(Beside);
		false -> ok
	    end;
	_ ->
	    ok
    end,
    case application:ensure_all_started(rester) of
	{ok, _} -> ok;
	{error, Reason} ->
	    erlang:error({rester, Reason})
    end.
