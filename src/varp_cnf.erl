%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2019, Tony Rogvall
%%% @doc
%%%    cnf dump clause set plugin
%%% @end
%%% Created : 18 Jun 2019 by Tony Rogvall <tony@rogvall.se>

-module(varp_cnf).
-behaviour(varp_plugin).

-export([run/2]).
-export([options/0]).

-include("varp.hrl").

options() ->
    [ #{ long => "type",
	 short => "t",
	 key   => type,
	 spec => {enum,[{"cnf",cnf}, {"snf", snf}]},
	 default => cnf,
	 description => "Write cnf or symbolic snf format."
       },
      #{ long => "file",
	 short => "f",
	 key  => file,
	 spec => string,
	 default => "",
	 description => "Filename of file to write clauses to."
       },
      #{ long => "symbols",
	 short => "s",
	 key   => symbols,
	 spec => {enum,[?BOOL]},
	 default => false,
	 description => "Emit symbol comments."
       },
      #{ long => "raw",
	 short => "r",
	 key   => raw,
	 spec => {enum,[?BOOL,{"debug",debug}]},
	 default => false,
	 description => "Output 'raw' clauses."
       }
    ].

run(Bs, Opts) ->
    emit(Bs, Opts).

%% output cnf clauses
emit(Bs, Opts) when is_record(Bs,bs), is_map(Opts) ->
    Raw = maps:get(raw, Opts),
    Type = maps:get(type, Opts),
    Symbols = maps:get(symbols, Opts),
    case maps:get(file, Opts) of
	"" ->
	    emit_fd(user, Type, Symbols, Raw, Bs);
	File ->
	    case file:open(File, [write]) of
		{ok,Fd} ->
		    try emit_fd(Fd, Type, Symbols, Raw, Bs) of
			R -> R
		    after
			file:close(Fd)
		    end;
		{error,Reason} ->
		    io:format("cnf error: unable to open file ~s (~w)\n",
			      [File, Reason]),
		    {?ERROR,Reason,Bs}
	    end
    end.

emit_fd(Fd, Type, Symbols, Raw, Bs) ->
    {VarMap, NumClauses, NumVars} = renumerate_clauses(Bs, Raw =/= false),
    case Type of
	cnf ->
	    emit_symbols(Fd, Symbols, Bs, VarMap),
	    io:format(Fd, "p cnf ~w ~w\n", [NumVars, NumClauses]);
	snf ->
	    io:format(Fd, "p snf ~w ~w\n", [NumVars, NumClauses])
    end,
    cnf_(Fd, Type, Raw, varp_nif:clauseset_first(Bs#bs.vp, delta), VarMap, Bs).


cnf_(_Fd,_Type,_Raw,false,_VarMap,Bs) ->
    {?CONTINUE,[],Bs};
cnf_(Fd,Type,Raw,I,VarMap,Bs) ->
    case varp_nif:get_clause(Bs#bs.vp, I, undefined, Raw=/=false) of
	true ->
	    cnf_(Fd,Type,Raw,varp_nif:clauseset_next(Bs#bs.vp,I),VarMap,Bs);
	CL when is_list(CL) ->
	    Fmt = case Type of
		      cnf -> format_cnf_clause(Bs,CL,Raw,VarMap); 
		      snf -> format_snf_clause(Bs,CL,Raw,VarMap)
		  end,
	    io:put_chars(Fd,[Fmt,"\n"]),
	    cnf_(Fd,Type,Raw,varp_nif:clauseset_next(Bs#bs.vp,I),VarMap,Bs)
    end.

format_cnf_clause(_Bs,CL,_,VarMap) ->
    [lists:join(" ", [integer_to_list(translate_literal(L,VarMap))||L<-CL]),
     " 0"].

format_snf_clause(Bs,CL,debug,_VarMap) ->
    [lists:join(" ", [varp_format:format_lit(Bs,L,true)||L<-CL]), "."];
format_snf_clause(Bs,CL,_,_VarMap) ->
    [lists:join(" ", [varp_format:format_lit(Bs,L,false)||L<-CL]), "."].

%% emit symbols as comments
%% 'c' <symbol> is <literal-number>     the variable's number in the file
%% 'c' <symbol> is true|false           decided, so folded out of the clauses
emit_symbols(_Fd, false, _Bs, _VarMap) ->
    ok;
emit_symbols(Fd, true, Bs, VarMap) ->
    N = varp:get_number_of_variables(Bs#bs.vp),
    lists:foreach(
      fun(I) ->
	      case varp_nif:get_symbol(Bs#bs.vp,I) of
		  [{Sym={_Name,_Args},bool,1,0}] ->
		      What = case maps:find(I, VarMap) of
				 {ok, M} -> M;
				 error -> varp_nif:value(Bs#bs.vp,I)
			     end,
		      io:format(Fd, "c ~s is ~w\n",
				[varp_format:format_symbol(Sym),What]);
		  _ ->
		      ok
	      end
      end,
      lists:seq(1,N)).

			  



%%
%% Count clause, and variabels. Also construct a
%% mapping into compact literal numbers
%%
renumerate_clauses(Bs, Raw) ->
    renumerate_clauses(Bs, Raw, #{}, 0).

renumerate_clauses(Bs, Raw, VarMap, NumClauses) ->
    renumerate_clauses(Bs, varp_nif:clauseset_first(Bs#bs.vp, delta),
		       Raw, VarMap, NumClauses).

renumerate_clauses(_Bs, false, _Raw, VarMap, NumClauses) ->
    {VarMap, NumClauses, maps:size(VarMap)};
renumerate_clauses(Bs, I, Raw, VarMap, NumClauses) ->
    I1 = varp_nif:clauseset_next(Bs#bs.vp,I),
    case varp_nif:get_clause(Bs#bs.vp, I, undefined, Raw) of
	true ->
	    renumerate_clauses(Bs,I1,Raw,VarMap,NumClauses);
	CL when is_list(CL) ->
	    VarMap1 = renumerate_clause(CL,VarMap),
	    renumerate_clauses(Bs,I1,Raw,VarMap1,NumClauses+1)
    end.

%% generate variabel mapping into a compact set of variables
renumerate_clause([L|Ls], VarMap) ->
    case translate_literal(L,VarMap) of 
	error ->
	    N = maps:size(VarMap),
	    renumerate_clause(Ls, maps:put(abs(L),N+1,VarMap));
	_M ->
	    renumerate_clause(Ls, VarMap)
    end;
renumerate_clause([], VarMap) ->
    VarMap.

translate_literal(?T, _VarMap) -> ?T;
translate_literal(?F, _VarMap) -> ?F;
translate_literal(L, VarMap) when L < 0 ->
    case maps:find(-L, VarMap) of
	error -> error;
	{ok, M} -> -M
    end;
translate_literal(L, VarMap) when L > 0 ->
    case maps:find(L, VarMap) of
	error -> error;
	{ok,M} -> M
    end.

-ifdef(unused).
%% count number of active clauses
count_number_of_clauses(Bs) ->
    count_number_of_clauses_(Bs, varp_nif:clauseset_first(Bs#bs.vp, delta), 0).

count_number_of_clauses_(_Bs, false, N) ->
    N;
count_number_of_clauses_(Bs, I, N) ->
    case varp_nif:get_clause(Bs#bs.vp, I, undefined, false) of
	true -> 
	    count_number_of_clauses_(Bs, varp_nif:clauseset_next(Bs#bs.vp,I),N);
	_CL when is_list(_CL) ->    
	    count_number_of_clauses_(Bs, varp_nif:clauseset_next(Bs#bs.vp,I),N+1)
    end.
-endif.
