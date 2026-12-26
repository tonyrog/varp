%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2026, Tony Rogvall
%%% @doc
%%%    Find number of 0-easy solution for sudoku17
%%% @end
%%% Created : 26 Dec 2026 by Tony Rogvall <tony@rogvall.se>

-module(sudoku_sat).

-export([start/0]).

-include("../src/varp.hrl").

start() ->
    Plugins = varp:load_plugins(),
    GOpts0 = varp:load_options(),
    GOpts  = GOpts0#{ method => count, print => noresult },
    Filename = filename:join([code:lib_dir(varp),"sudoku","sudoku.varp"]),
    {ok,Assignments,Formula,GOpts1} = varp:load([{file,Filename}], GOpts),
    Do = [{varp_satisfy,#{}}],
    Bs0 = varp_formula:new(GOpts1),
    {Main,Bs1} = try varp_formula:build_assignment_defs(Assignments, Bs0) of
		    Bs0_0 ->
			case varp_formula:build(Formula,Bs0_0) of
			    {{bool,Var0},Bs0_1} -> 
				{Var0,Bs0_1};
			    {{uint,1,[Var0]},Bs0_1} ->
				{Var0,Bs0_1};
			    {undefined,Bs0_1} -> 
				{undefined,Bs0_1}; %% validate etc
			    {{_Type,_N,Vs},Bs0_1} -> 
				VsB = [{bool,Vi} || Vi <- Vs],
				{{bool,M0},Bs0_2} = varp_formula:any(VsB,Bs0_1),
				{M0,Bs0_2}
			end
		catch
		    throw:contradiction ->
			{false, Bs0}
		end,
    Dataname = filename:join([code:lib_dir(varp),"sudoku","sudoku17.txt"]),
    {ok, Data} = file:read_file(Dataname),
    DataLines0 = binary:split(Data, <<"\n">>, [global, trim]),
    DataLines1 = [string:trim(Line, both) || Line <- DataLines0],
    NumLines = length(DataLines1),
    DataLines = lists:zip(lists:seq(1, NumLines), DataLines1),
    
    Translate = fun($.) -> 0;
		   (X) when X >= $0, X =< $9 -> (X-$0)
		end,
    Ps = [var({p,<<"S">>,[I,J,K]},Bs1) || 
	     I <- lists:seq(1,9), J <- lists:seq(1,9), K <- lists:seq(1,9)],
    Bs = Bs1#bs { main = Main },

    lists:foldl(
      fun({Ln,Bin}, N) ->
	      Line = binary_to_list(Bin),
	      %% io:format("Line ~w: ~s\n", [Ln, Line]),
	      Ns = [Translate(I) || I <- lists:sublist(Line,81)],
	      0 = varp_nif:push(Bs#bs.vp),
	      assign(Bs, Ps, Ns),
	      N2 = try varp:do(Do, N, Bs) of
		       {?DONE, N1, _} ->
			   N1;
		       {?CONTINUE, N1, _} ->
			   case varp:one_model(Bs) of
			       false -> 
				   N1;
			       _ ->
				   N1+1
			   end
		   catch
		       error:Error ->
			   error(Error)
		   end,
	      varp_nif:pop(Bs#bs.vp, 0),
	      io:format("Ln: ~w ~w = ~.2f%\n", [Ln, N2, 100*(N2 / Ln)]),
	      N2
      end, 0, DataLines).

assign(Bs, [K1,K2,K3,K4,K5,K6,K7,K8,K9|Vars], [V|Vals]) ->
    if V =:= 0 -> 
	    assign(Bs, Vars, Vals);
       true ->
	    Ks = [K1,K2,K3,K4,K5,K6,K7,K8,K9],
	    Xs = [(D-$0) || 
		     D <-tl(integer_to_list(2#1000000000+(1 bsl (V-1)),2))],
	    Vs = [element(X+1, {?F,?T}) || X <- lists:reverse(Xs)],
	    %% io:format("assign ~w, ~w\n", [Ks, Vs]),
	    varp_formula:install_bindings(Bs,?TOP_LEVEL,lists:zip(Ks,Vs)),
	    assign(Bs, Vars, Vals)
    end;
assign(_, [], []) ->
    ok.

var(Var, Bs) ->
    {{bool,X}, _Bs1} = varp_formula:variable(Var, Bs),
    %% io:format("VAR: ~w = ~w\n", [Var, X]),
    X.


    

