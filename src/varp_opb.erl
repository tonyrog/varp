%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2026, Tony Rogvall
%%% @doc
%%%    Parse common pb formats
%%% @end
%%% Created :  2 Dec 2026 by Tony Rogvall <tony@rogvall.se>

-module(varp_opb).

-export([load/1]).
-export([parse/1]).

%% -compile(export_all).

-include("varp.hrl").

-define(NOT_EQUAL_SIGN,     16#2260).
-define(GREATER_EQUAL_SIGN, 16#2265).
-define(LESS_EQUAL_SIGN,    16#2266).
-define(SMALL_TIDLE,        16#02DC).

load(File) ->
    case file:read_file(File) of
	{ok,Bin} ->
	    parse(Bin);
	Error -> Error
    end.

parse(Bin) ->
    Cs = unicode:characters_to_list(Bin),
    parse(Cs, 1, []).

%% parse one clause or function
parse([],Ln,Acc) ->
    case lists:reverse(Acc) of
	Clauses = [{min,_} |_] -> {pbo, Clauses};
	Clauses = [{max,_} |_] -> {pbo, Clauses};
	Clauses -> {pbs, Clauses}
    end;
parse([$\s|Cs],Ln,Acc) -> parse(Cs,Ln,Acc);
parse([$\t|Cs],Ln,Acc) -> parse(Cs,Ln,Acc);
parse([$*|Cs],Ln,Acc) -> parse(skip_comment(Cs),Ln+1,Acc);
parse([$\r,$\n|Cs],Ln,Acc) -> parse(Cs,Ln+1,Acc);
parse([$\n|Cs],Ln,Acc) -> parse(Cs,Ln+1,Acc);
parse([$\r|Cs],Ln,Acc) -> parse(Cs,Ln+1,Acc);
parse("min:"++Cs,Ln,Acc) ->
    case terms(Cs, Ln, []) of
	{Ts,Cs1,Ln1} when is_list(Ts) ->
	    parse(Cs1, Ln1, [{min, Ts}|Acc])
    end;
parse("max:"++Cs,Ln,Acc) ->
    case terms(Cs, Ln, []) of
	{Ts,Cs1,Ln1} when is_list(Ts) ->
	    parse(Cs1, Ln1, [{max, Ts}|Acc])
    end;
parse(Cs, Ln, Acc) ->
    case terms(Cs,Ln) of
	{Err={error,_Ln,_Reason},Cs1} ->
	    {Err,Cs1};
	{[],Cs1,Ln1} ->
	    parse(Cs1, Ln1, Acc);
	{Clause,Cs1,Ln1} ->
	    parse(Cs1, Ln1, [Clause|Acc])
    end.

terms(Cs,Ln) ->
    terms(Cs, Ln, []).

terms([$\s|Cs],Ln,Ts) -> terms(Cs,Ln,Ts);
terms([$\t|Cs],Ln,Ts) -> terms(Cs,Ln,Ts);
terms([$\n|Cs],Ln,Ts) -> terms(Cs,Ln+1,Ts);
terms([$\r,$\n|Cs],Ln,Ts) -> terms(Cs,Ln+1,Ts);
terms([$\r|Cs],Ln,Ts) -> terms(Cs,Ln+1,Ts);
terms(">="++Cs1, Ln, Ts) -> cla('>=',Cs1,Ln,Ts);
terms([?GREATER_EQUAL_SIGN]++Cs1,Ln,Ts) -> cla('>=',Cs1,Ln,Ts);
terms("<="++Cs1,Ln,Ts)                   -> cla('<=',Cs1,Ln,Ts);
terms([?LESS_EQUAL_SIGN]++Cs1,Ln,Ts)    -> cla('<=',Cs1,Ln,Ts);
terms("="++Cs1,Ln,Ts)                   -> cla('=', Cs1,Ln,Ts);
terms("!="++Cs1,Ln,Ts)                  -> cla('!=',Cs1,Ln,Ts);	
terms([?NOT_EQUAL_SIGN]++Cs1,Ln,Ts)     -> cla('!=', Cs1,Ln,Ts);
terms("<"++Cs1,Ln,Ts)                   -> cla('<',Cs1,Ln,Ts);
terms(">"++Cs1,Ln,Ts)                   -> cla('>',Cs1,Ln,Ts);
terms(";"++Cs1,Ln,Ts) -> {lists:reverse(Ts),Cs1,Ln};
terms([], Ln, Ts) -> {lists:reverse(Ts),[],Ln};
terms(Cs1, Ln, Ts) -> %% assume integer +A -A
    case string:to_integer(Cs1) of
	{error, no_integer} ->
	    {{error,Ln,no_integer},Cs1};
	{C,Cs2} when is_integer(C) ->
	    case literals(Cs2,Ln) of
		{Err={error,_Ln,_Reason},Cs3} -> {Err,Cs3};
		{Lit,Cs3,Ln1} -> terms(Cs3, Ln1, [{C,Lit}|Ts])
	    end
    end.

cla(Op,[$\s|Cs],Ln,Ts) -> cla(Op,Cs,Ln,Ts);
cla(Op,[$\t|Cs],Ln,Ts) -> cla(Op,Cs,Ln,Ts);
cla(Op,[$\n|Cs],Ln,Ts) -> cla(Op,Cs,Ln+1,Ts);
cla(Op,[$\r,$\n|Cs],Ln,Ts) -> cla(Op,Cs,Ln+1,Ts);
cla(Op,[$\r|Cs],Ln,Ts) -> cla(Op,Cs,Ln+1,Ts);
cla(Op,Cs,Ln,Ts) ->
    {C, Cs1} = string:to_integer(Cs),
    case skip_blank(Cs1, Ln) of
	{";"++Cs2, Ln1} ->
	    {{clause, Op, lists:reverse(Ts), C}, Cs2, Ln1};
	{Cs2, Ln1} ->
	    {{error,Ln,missing_semicolon}, Cs2, Ln1}
    end.

%% literal support non-linear format like 
%% -2 x1 x2  and -1 ~x1 x2
literals(Cs, Ln) ->
    case literals_(Cs, Ln, []) of
	{[L],Cs1,Ln} -> {L, Cs1, Ln};
	{Ls,Cs1,Ln} -> {Ls, Cs1, Ln}
    end.
	    
literals_(Cs, Ln, Acc) ->
    case literal(Cs, Ln) of
	{{error,_Ln,_Reason},_Cs1} when Acc =/= [] ->
	    {lists:reverse(Acc),Cs,Ln};
	{Err={error,_Ln,_Reason},_Cs1} -> {Err,Cs};
	{L, Cs1, Ln1} ->
	     literals_(Cs1, Ln1, [L|Acc])
    end.

literal([$\s|Cs],Ln) -> literal(Cs,Ln);
literal([$\t|Cs],Ln) -> literal(Cs,Ln);
literal([$\n|Cs],Ln) -> literal(Cs,Ln+1);
literal([$\r,$\n|Cs],Ln) -> literal(Cs,Ln+1);
literal([$\r|Cs],Ln) -> literal(Cs,Ln+1);
literal([?SMALL_TIDLE]++Cs, Ln) ->
    case literal_(Cs,Ln) of
	{Err={error,_Ln,_Reason},Cs1} -> {Err,Cs1,Ln};
	{X,Cs1,Ln1}     -> {{'not',X}, Cs1, Ln1}
    end;
literal([$~|Cs], Ln) ->  
    case literal_(Cs,Ln) of
	{Err={error,_Ln,_Reason},Cs1} -> {Err,Cs1,Ln};
	{X,Cs1,Ln1}     -> {{'not',X}, Cs1, Ln1}
    end;
literal([$*|Cs], Ln) ->
    literal_(Cs, Ln);
literal(Cs, Ln) ->
    literal_(Cs, Ln).

literal_(Cs0=[C|Cs],Ln) ->
    if C >= $a, C =< $z -> literal__(Cs, Ln, [C]);
       C >= $A, C =< $Z -> literal__(Cs, Ln, [C]);
       true -> {{error,Ln,missing_literal},Cs0}
    end.

literal__(Cs0=[C|Cs], Ln, Acc) ->
    if C >= $a, C =< $z -> literal__(Cs, Ln, [C|Acc]);
       C >= $A, C =< $Z -> literal__(Cs, Ln, [C|Acc]);
       C >= $0, C =< $9 -> literal__(Cs, Ln, [C|Acc]);
       true -> {make_variable(lists:reverse(Acc)),Cs0,Ln}
    end.

make_variable(Cs) ->
    unicode:characters_to_binary(Cs).

skip_comment([$\s|Cs]) -> skip_comment(Cs);
skip_comment([$\t|Cs]) -> skip_comment(Cs);
skip_comment([$\n|Cs]) -> Cs;
skip_comment([$\r,$\n|Cs]) -> Cs;
skip_comment([$\r|Cs]) -> Cs;
skip_comment([_|Cs]) ->  skip_comment(Cs);
skip_comment([]) -> [].

skip_blank([$\s|Cs],Ln) -> skip_blank(Cs,Ln);
skip_blank([$\t|Cs],Ln) -> skip_blank(Cs,Ln);
skip_blank([$\n|Cs],Ln) -> skip_blank(Cs,Ln+1);
skip_blank([$\r,$\n|Cs],Ln) -> skip_blank(Cs, Ln+1);
skip_blank([$\r|Cs],Ln) -> skip_blank(Cs, Ln+1);
skip_blank(Cs,Ln) -> {Cs,Ln}.
