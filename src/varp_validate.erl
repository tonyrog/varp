%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2019, Tony Rogvall
%%% @doc
%%%    varp plugin to validate a proof log
%%%
%%%    The log written by --proof-output text|binary is read back
%%%    into the proof table and replayed against the formula as
%%%    built, the same replay --proof-output memory does on the
%%%    search's own log (varp_proof): every learnt clause is checked
%%%    by RUP, the refutation is marked back to its core.  The
%%%    formula is built from the same file and options as the run
%%%    that wrote the log; a step the formula cannot derive is
%%%    reported as not derivable.
%%% @end
%%% Created : 18 Jun 2019 by Tony Rogvall <tony@rogvall.se>

-module(varp_validate).
-behaviour(varp_plugin).
-export([options/0, run/2]).
-export([read_steps/3]).

-include("varp.hrl").

options() ->
    [#{ long => "type",
	short => "t",
	key   => type,
	spec => {enum,
		 [{"none", none},
		  {"user", user},
		  {"undefined", undefined},
		  {"text", text},
		  {"binary", binary}]},
	default => undefined,
	description => "Proof type: text or binary, the --proof-output "
	    "of the run that wrote the log."
      },
     #{ long => "file",
	short => "f",
	key  => file,
	spec => string,
	default => "",
	description => "Proof log file."
      }
    ].

run(Bs, Param) when is_record(Bs, bs), is_map(Param) ->
    T = case maps:get(type, Param) of
	    undefined -> varp_nif:getopt(Bs#bs.vp, proof_output);
	    Type -> Type
	end,
    F = case maps:get(file, Param) of
	    "" ->
		File = varp_nif:getopt(Bs#bs.vp, proof_file),
		Dir  = varp_nif:getopt(Bs#bs.vp, outdir),
		if Dir =:= "" -> File;
		   true -> filename:join(Dir, File)
		end;
	    File -> File
	end,
    close_proof_output(Bs),
    case read_steps(F, T, Bs) of
	{ok, Steps} ->
	    validate(Steps, Bs);
	{error, Reason} ->
	    io:format("error: ~s\n", [format_error(Reason)]),
	    {?ERROR, "read error", Bs}
    end.

%% the steps into a proof table, the clone of the formula as it stands
%% (the replay asserts the main literal itself, as the search did),
%% and the replay
validate(Steps, Bs) ->
    P = varp_proof:open(),
    try
	lists:foreach(fun({Kind, Clause}) -> varp_proof:add(P, Kind, Clause) end,
		      Steps),
	varp_proof:clone(P, Bs#bs.vp),
	Summary = varp_proof:replay(P, Bs),
	io:format("% ~s\n", [varp_proof:format_summary(Summary)]),
	case Summary of
	    #{ replayed := false } ->
		io:format("NO REFUTATION\n"),
		{?CONTINUE, [], Bs};
	    #{ failed := [] , refuted := R } when R =/= false ->
		io:format("VALIDATED\n"),
		{?INCONSISTENT, [], Bs};
	    #{ failed := Failed } ->
		io:format("INVALID: ~w steps not derivable\n", [length(Failed)]),
		{?ERROR, "invalid", Bs}
	end
    after
	varp_proof:close(P)
    end.

%% ------------------------------------------------------------------
%% Reading the log: [{a | d, [Literal]}], the clauses in the
%% variable numbers of Bs
%% ------------------------------------------------------------------

read_steps(File, Type, Bs) ->
    case file:read_file(File) of
	{ok, Bin} when Type =:= binary ->
	    try {ok, binary_steps(Bin, [])}
	    catch throw:Reason -> {error, Reason}
	    end;
	{ok, Bin} ->   %% text, user
	    try {ok, text_steps(Bin, Bs)}
	    catch throw:Reason -> {error, Reason}
	    end;
	{error, Reason} ->
	    {error, {file, File, Reason}}
    end.

%% binary: a prefix byte, the literals as 7-bit varints (sign in the
%% low bit, as varp_nif:compress_clause writes them), a 0 byte
binary_steps(<<>>, Acc) ->
    lists:reverse(Acc);
binary_steps(<<0, Rest/binary>>, Acc) ->   %% the writer's own terminator
    binary_steps(Rest, Acc);
binary_steps(<<Prefix, Rest/binary>>, Acc) when Prefix =:= $a; Prefix =:= $d ->
    {Clause, Rest1} = binary_clause(Rest, []),
    Kind = if Prefix =:= $a -> a; true -> d end,
    binary_steps(Rest1, [{Kind, Clause} | Acc]);
binary_steps(<<Prefix, _/binary>>, _Acc) ->
    throw({bad_prefix, Prefix}).

binary_clause(<<0, Rest/binary>>, Acc) ->
    {lists:reverse(Acc), Rest};
binary_clause(Bin, Acc) ->
    {X, Rest} = varint(Bin, 0, 0),
    L = case X band 1 of
	    1 -> -(X bsr 1);
	    0 -> X bsr 1
	end,
    binary_clause(Rest, [L | Acc]).

varint(<<B, Rest/binary>>, Shift, Acc) when B >= 16#80 ->
    varint(Rest, Shift + 7, Acc bor ((B band 16#7f) bsl Shift));
varint(<<B, Rest/binary>>, Shift, Acc) ->
    {Acc bor (B bsl Shift), Rest};
varint(<<>>, _, _) ->
    throw(truncated).

%% text: one clause a line, "d " before a deletion, "c " a comment,
%% literals as symbols (!P(1,4)) or numbers, 0 last; a clause may
%% run over several lines
text_steps(Bin, Bs) ->
    Lines = [L || L <- string:split(Bin, "\n", all), L =/= <<>>],
    text_steps(Lines, Bs, [], []).

text_steps([], _Bs, [], Acc) ->
    lists:reverse(Acc);
text_steps([], _Bs, _Partial, _Acc) ->
    throw(truncated);
text_steps([<<"c ", _/binary>> | Lines], Bs, Partial, Acc) ->
    text_steps(Lines, Bs, Partial, Acc);
text_steps([Line | Lines], Bs, Partial, Acc) ->
    {Kind, Text} = case {Partial, Line} of
		       {[], <<"d ", T/binary>>} -> {d, T};
		       {[], _} -> {a, Line};
		       {[{K, _} | _], _} -> {K, Line}
		   end,
    Ts = case varp:tokens(binary_to_list(Text)) of
	     {ok, Ts0} -> Ts0;
	     Error -> throw({tokens, Line, Error})
	 end,
    Prev = lists:append([T || {_, T} <- lists:reverse(Partial)]),
    case varp_snf:parse(Prev ++ Ts ++ [{'.', 1}]) of
	{ok, CL} ->
	    case lists:last(CL) of
		0 ->
		    Clause = [literal(X, Bs) || X <- CL, X =/= 0],
		    text_steps(Lines, Bs, [], [{Kind, Clause} | Acc]);
		_ ->
		    text_steps(Lines, Bs, [{Kind, Ts} | Partial], Acc)
	    end;
	Err2 ->
	    throw({parse, Line, Err2})
    end.

literal(Li, _Bs) when is_integer(Li) -> Li;
literal({lop, 'not', X}, Bs) -> -variable(X, Bs);
literal({'not', X}, Bs) -> -variable(X, Bs);
literal(X, Bs) -> variable(X, Bs).

variable({p, Name, Args}, Bs) ->
    Sym = {Name, [arg(A) || A <- Args]},
    case varp_nif:find_symbol(Bs#bs.vp, Sym) of
	{_Type, V} when is_integer(V) -> V;
	_ -> throw({symbol, Sym})
    end;
variable(X, _Bs) ->
    throw({literal, X}).

arg(V) when is_integer(V) -> V;
arg({const, V}) -> V;
arg({uint, _, V}) -> V;
arg(V) -> V.

format_error({file, File, Reason}) ->
    io_lib:format("~s: ~s", [File, file:format_error(Reason)]);
format_error(truncated) ->
    "the log ends inside a clause";
format_error({bad_prefix, P}) ->
    io_lib:format("not a binary log, prefix ~w", [P]);
format_error({symbol, {Name, Args}}) ->
    io_lib:format("the formula has no symbol ~s~p", [Name, Args]);
format_error({tokens, Line, _}) ->
    io_lib:format("cannot read the line ~s", [Line]);
format_error({parse, Line, _}) ->
    io_lib:format("cannot parse the line ~s", [Line]);
format_error(Reason) ->
    io_lib:format("~p", [Reason]).

close_proof_output(Bs) ->
    case Bs#bs.proof_fd of
	{memory, _} -> ok;
	undefined -> ok;
	user -> ok;
	Fd -> file:close(Fd)
    end.
