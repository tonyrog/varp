%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2026, Tony Rogvall
%%% @doc
%%%    Parse common pb formats
%%% @end
%%% Created :  2 Dec 2026 by Tony Rogvall <tony@rogvall.se>

-module(varp_opb).
-behaviour(varp_plugin).

-export([load/1]).
-export([parse/1]).
-export([build/2, objective_value/1, bound/2]).
%% the opb plugin: the clause database as an OPB file
-export([options/0, run/2]).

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
parse([],_Ln,Acc) ->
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
    objective(min, Cs, Ln, Acc);
parse("max:"++Cs,Ln,Acc) ->
    objective(max, Cs, Ln, Acc);
parse(Cs, Ln, Acc) ->
    case terms(Cs,Ln) of
	{Err={error,_Ln,_Reason},Cs1} ->
	    {Err,Cs1};
	{[],Cs1,Ln1} ->
	    parse(Cs1, Ln1, Acc);
	{Clause,Cs1,Ln1} ->
	    parse(Cs1, Ln1, [Clause|Acc])
    end.

objective(Dir, Cs, Ln, Acc) ->
    case terms(Cs, Ln, []) of
	{Err={error,_Ln,_Reason},Cs1} -> {Err,Cs1};
	{Ts,Cs1,Ln1} when is_list(Ts) -> parse(Cs1, Ln1, [{Dir, Ts}|Acc])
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
    case string:to_integer(Cs) of
	{error, no_integer} ->
	    {{error,Ln,no_integer},Cs};
	{C, Cs1} ->
	    case skip_blank(Cs1, Ln) of
		{";"++Cs2, Ln1} ->
		    {{clause, Op, lists:reverse(Ts), C}, Cs2, Ln1};
		{Cs2, _Ln1} ->
		    {{error,Ln,missing_semicolon}, Cs2}
	    end
    end.

%% literal support non-linear format like 
%% -2 x1 x2  and -1 ~x1 x2
literals(Cs, Ln) ->
    case literals_(Cs, Ln, []) of
	{Err={error,_Ln,_Reason},Cs1} -> {Err, Cs1};
	{[L],Cs1,Ln1} -> {L, Cs1, Ln1};
	{Ls,Cs1,Ln1} -> {Ls, Cs1, Ln1}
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
    negated(Cs, Ln);
literal([$~|Cs], Ln) ->
    negated(Cs, Ln);
literal([$*|Cs], Ln) ->
    literal_(Cs, Ln);
literal(Cs, Ln) ->
    literal_(Cs, Ln).

negated(Cs, Ln) ->
    case literal_(Cs,Ln) of
	{Err={error,_Ln,_Reason},Cs1} -> {Err,Cs1};
	{X,Cs1,Ln1}     -> {{'not',X}, Cs1, Ln1}
    end.

literal_(Cs0=[C|Cs],Ln) ->
    if C >= $a, C =< $z -> literal__(Cs, Ln, [C]);
       C >= $A, C =< $Z -> literal__(Cs, Ln, [C]);
       true -> {{error,Ln,missing_literal},Cs0}
    end.

literal__(Cs0=[C|Cs], Ln, Acc) ->
    if C >= $a, C =< $z -> literal__(Cs, Ln, [C|Acc]);
       C >= $A, C =< $Z -> literal__(Cs, Ln, [C|Acc]);
       C >= $0, C =< $9 -> literal__(Cs, Ln, [C|Acc]);
       C =:= $_ -> literal__(Cs, Ln, [C|Acc]);
       true -> {make_variable(lists:reverse(Acc)),Cs0,Ln}
    end;
literal__([], Ln, Acc) ->
    {make_variable(lists:reverse(Acc)),[],Ln}.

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

%% ------------------------------------------------------------------
%% Building (varp_formula calls this for a {pbs|pbo, Clauses} formula):
%% every constraint is a fact in the solver (varp_linear:assert, a rule
%% or the comparison's tree), a product of literals is an and gate,
%% a variable is a boolean symbol of the formula (so it is printed in
%% models as any other), and the objective is kept in Bs for the
%% search to improve on (varp_backjump, varp_backtrack).
%% ------------------------------------------------------------------
build(Clauses, Bs) ->
    {{bool, ?T}, lists:foldl(fun build_clause/2, Bs, Clauses)}.

build_clause({clause, Op, Terms0, C}, Bs) ->
    {Terms, Bs1} = term_literals(Terms0, Bs),
    varp_linear:assert(Op, Terms, C, Bs1);
build_clause({Dir, Terms0}, Bs) when Dir =:= min; Dir =:= max ->
    Bs#bs.objective =:= undefined orelse error(two_objectives),
    {Terms, Bs1} = term_literals(Terms0, Bs),
    Bs1#bs{ objective = {Dir, Terms, undefined} }.

term_literals(Terms, Bs) ->
    lists:mapfoldl(fun({A, L}, B) ->
			   {Lit, B1} = literal_of(L, B),
			   {{A, Lit}, B1}
		   end, Bs, Terms).

literal_of(Name, Bs) when is_binary(Name) ->
    {{bool, L}, Bs1} = varp_formula:build({p, Name, []}, Bs),
    {L, Bs1};
literal_of({'not', X}, Bs) ->
    {L, Bs1} = literal_of(X, Bs),
    {varp_circuit:inv(L), Bs1};
literal_of(Xs, Bs) when is_list(Xs) ->
    {Ls, Bs1} = lists:mapfoldl(fun literal_of/2, Bs, Xs),
    {varp_circuit:all(Bs1#bs.vp, Ls), Bs1}.

%% the objective's value in the model the solver stands in
objective_value(#bs{ objective = {_, Terms, _}, vp = Vp }) ->
    varp_linear:value_of_terms(Terms, Vp).

%% V found: say so, and demand better of the next model (at level 0,
%% the search has to have popped).  optimum when nothing can be better.
bound(Bs = #bs{ objective = {Dir, Terms, _} }, V) ->
    io:format("o ~w\n", [V]),
    Bs1 = Bs#bs{ objective = {Dir, Terms, V} },
    try case Dir of
	    min -> varp_linear:assert('<', Terms, V, Bs1);
	    max -> varp_linear:assert('>', Terms, V, Bs1)
	end of
	Bs2 -> {ok, Bs2}
    catch
	throw:contradiction -> {optimum, Bs1}
    end.

%% ------------------------------------------------------------------
%% The opb plugin: what the solver holds, clauses and rules, written
%% as OPB (the dump counterpart of the cnf plugin).  Variables are
%% renumbered x1..xN over those that occur; --symbols names them in
%% comments.  A clause is a >= 1 constraint, a >= rule is itself, an
%% equality rule with a guard is the guarded big-M pair and, for the
%% other direction (!g -> sum != c), a split variable d <-> sum > c
%% in three more constraints, so the models correspond one to one.
%% Literals decided at the top level are folded in, as the cnf dump
%% does.  The objective of an OPB source (or --max as its negation)
%% comes out as min:.
%% ------------------------------------------------------------------
options() ->
    [ #{ long => "file",
	 short => "f",
	 key  => file,
	 spec => string,
	 default => "",
	 description => "Filename of file to write the constraints to."
       },
      #{ long => "symbols",
	 short => "s",
	 key   => symbols,
	 spec => {enum,[?BOOL]},
	 default => false,
	 description => "Emit the symbol of every variable as a comment "
		        "(--native: name the literals)."
       },
      #{ long => "native",
	 key   => native,
	 spec => {enum,[?BOOL]},
	 default => false,
	 description => "Write the clauses and rules as the solver holds them: "
		        "varp's variable numbers, nothing folded, clauses as "
		        "comments, an equality rule with its guard. Not OPB."
       }
    ].

run(Bs, Opts) when is_record(Bs, bs), is_map(Opts) ->
    Symbols = maps:get(symbols, Opts),
    Emit = case maps:get(native, Opts) of
	       true -> fun emit_native/3;
	       false -> fun emit_fd/3
	   end,
    case maps:get(file, Opts) of
	"" ->
	    Emit(user, Symbols, Bs);
	File ->
	    case file:open(File, [write]) of
		{ok, Fd} ->
		    try Emit(Fd, Symbols, Bs)
		    after file:close(Fd)
		    end;
		{error, Reason} ->
		    io:format("opb error: unable to open file ~s (~w)\n",
			      [File, Reason]),
		    {?ERROR, Reason, Bs}
	    end
    end.

%%--------------------------------------------------------------------
%% --native: what the solver holds, as it holds it.  Literals are
%% varp's own (x17, !x17; with --symbols the symbol, X[3]), nothing is
%% folded by the top level's values and no variable is split: a clause
%% is a comment "* {x1,!x2}", a rule "+1 x1 +2 !x2 >= 2 ;" and an
%% equality rule "g <-> +1 x1 +1 x2 = 1 ;" with its guard (1: holds,
%% 0: its negation holds).  The top level's values come last as
%% "* x3 = 1".  Readable, not an OPB file.
%%--------------------------------------------------------------------

emit_native(Fd, Symbols, Bs) ->
    Vp = Bs#bs.vp,
    Lit = fun(L) -> native_lit(Bs, Symbols, L) end,
    Clauses = native_clauses(Vp, varp_nif:clauseset_first(Vp, delta), Lit, []),
    Rules = native_rules(Vp, 0, varp_nif:rule_count(Vp), Lit, []),
    Facts = [[Lit(V), " = ", case varp_nif:value(Vp, V) of true -> "1"; false -> "0" end]
	     || V <- lists:seq(1, varp:get_number_of_variables(Vp)),
		varp_nif:value(Vp, V) =/= undefined],
    io:format(Fd, "* native: ~w clauses, ~w rules, ~w decided of ~w variables\n",
	      [length(Clauses), length(Rules), length(Facts),
	       varp:get_number_of_variables(Vp)]),
    [io:format(Fd, "* ~s\n", [C]) || C <- Clauses],
    case Bs#bs.objective of
	{Dir, Terms, _} ->
	    io:format(Fd, "~w: ~s;\n",
		      [Dir, [native_term(A, L, Lit) || {A, L} <- Terms, is_integer(L)]]);
	undefined -> ok
    end,
    [io:format(Fd, "~s\n", [R]) || R <- Rules],
    [io:format(Fd, "* ~s\n", [F]) || F <- Facts],
    {?CONTINUE, [], Bs}.

native_lit(Bs, true, L) ->
    varp_format:format_lit(Bs, L);
native_lit(_Bs, false, L) when L < 0 ->
    ["!x", integer_to_list(-L)];
native_lit(_Bs, false, L) ->
    ["x", integer_to_list(L)].

native_term(A, L, Lit) ->
    [if A < 0 -> ""; true -> "+" end, integer_to_list(A), " ", Lit(L), " "].

native_clauses(_Vp, false, _Lit, Acc) ->
    lists:reverse(Acc);
native_clauses(Vp, I, Lit, Acc) ->
    Acc1 = case varp_nif:get_clause(Vp, I, undefined, true) of
	       Ls when is_list(Ls) ->
		   [["{", lists:join(",", [Lit(L) || L <- Ls]), "}"] | Acc];
	       _ -> Acc
	   end,
    native_clauses(Vp, varp_nif:clauseset_next(Vp, I), Lit, Acc1).

native_rules(_Vp, Rix, Count, _Lit, Acc) when Rix >= Count ->
    lists:reverse(Acc);
native_rules(Vp, Rix, Count, Lit, Acc) ->
    Acc1 = case varp_nif:get_rule(Vp, Rix) of
	       false -> Acc;
	       #{ terms := Ts, c := C } = R ->
		   Sum = [native_term(A, L, Lit) || {A, L} <- Ts],
		   Line = case R of
			      #{ eq := true, g := G } ->
				  [guard(G, Lit), " <-> ", Sum, "= ", integer_to_list(C), " ;"];
			      _ ->
				  [Sum, ">= ", integer_to_list(C), " ;"]
			  end,
		   [Line | Acc]
	   end,
    native_rules(Vp, Rix + 1, Count, Lit, Acc1).

guard(true, _Lit) -> "1";
guard(false, _Lit) -> "0";
guard(G, Lit) -> Lit(G).

%% the dump state: varp variable -> x number, the next number (split
%% variables take numbers of their own), the lines in reverse
-record(d, { map = #{}, n = 0, lines = [], unsat = false }).

emit_fd(Fd, Symbols, Bs) ->
    Vp = Bs#bs.vp,
    D1 = clauses(Vp, varp_nif:clauseset_first(Vp, delta), #d{}),
    D2 = rules(Vp, 0, varp_nif:rule_count(Vp), D1),
    {Obj, D3} = objective(Bs, D2),
    D4 = facts(Bs, Symbols, D3),
    io:format(Fd, "* #variable= ~w #constraint= ~w\n",
	      [D4#d.n, length(D4#d.lines)]),
    D4#d.unsat andalso io:format(Fd, "* unsatisfiable: a constraint no literal is left in\n"),
    Symbols andalso symbols(Fd, Bs, D4),
    io:put_chars(Fd, Obj),
    io:put_chars(Fd, lists:reverse(D4#d.lines)),
    {?CONTINUE, [], Bs}.

%% the top level's decisions on the variables that occur, which the
%% folding took out of the constraints, as unit constraints; with
%% --symbols on every decided variable that has a name as well
facts(Bs, Symbols, D) ->
    Vp = Bs#bs.vp,
    Named = case Symbols of
		true -> [V || V <- lists:seq(1, varp:get_number_of_variables(Vp)),
			      varp_nif:get_symbol(Vp, V) =/= []];
		false -> []
	    end,
    Vars = lists:usort([V || V <- maps:keys(D#d.map), is_integer(V)] ++ Named),
    lists:foldl(fun(V, Dd) ->
			case varp_nif:value(Vp, V) of
			    true -> line([{1, V}], ">=", 1, Dd);
			    false -> line([{1, -V}], ">=", 1, Dd);
			    undefined -> Dd
			end
		end, D, Vars).

symbols(Fd, Bs, #d{ map = Map }) ->
    lists:foreach(
      fun({V, N}) when is_integer(V) ->
	      case varp_nif:get_symbol(Bs#bs.vp, V) of
		  [] -> ok;
		  _ -> io:format(Fd, "* x~w is ~s\n", [N, varp_format:format_lit(Bs, V, false)])
	      end;
	 ({{d, _}, N}) ->
	      io:format(Fd, "* x~w is a split variable of the dump\n", [N])
      end, lists:keysort(2, maps:to_list(Map))).

clauses(_Vp, false, D) ->
    D;
clauses(Vp, I, D) ->
    D1 = case varp_nif:get_clause(Vp, I, undefined, false) of
	     true -> D;                       %% holds already
	     false -> D#d{ unsat = true };
	     [] -> D#d{ unsat = true };
	     Ls -> line([{1, L} || L <- Ls], ">=", 1, D)
	 end,
    clauses(Vp, varp_nif:clauseset_next(Vp, I), D1).

rules(_Vp, Rix, Count, D) when Rix >= Count ->
    D;
rules(Vp, Rix, Count, D) ->
    D1 = case varp_nif:get_rule(Vp, Rix) of
	     false -> D;                      %% deleted
	     #{ terms := Ts0, c := C0 } = R ->
		 {Ts, C} = fold(Vp, Ts0, C0),
		 case R of
		     #{ eq := true, g := G } -> eq_rule(Ts, C, lit_value(Vp, G), D);
		     _ -> ge_rule(Ts, C, D)
		 end
	 end,
    rules(Vp, Rix + 1, Count, D1).

%% the terms the top level has not decided, the bound they still have to meet
fold(Vp, Ts, C) ->
    lists:foldr(fun({A, L}, {Acc, C1}) ->
			case varp_nif:value(Vp, L) of
			    true -> {Acc, C1 - A};
			    false -> {Acc, C1};
			    undefined -> {[{A, L} | Acc], C1}
			end
		end, {[], C}, Ts).

lit_value(_Vp, G) when is_boolean(G) -> G;
lit_value(Vp, G) ->
    case varp_nif:value(Vp, G) of
	undefined -> G;
	B -> B
    end.

ge_rule(_Ts, C, D) when C =< 0 -> D;
ge_rule([], _C, D) -> D#d{ unsat = true };
ge_rule(Ts, C, D) -> line(Ts, ">=", C, D).

%% g <-> sum = c over the undecided terms (coefficients positive, so
%% the sum ranges over 0..Hi)
eq_rule(Ts, C, G, D) ->
    Hi = lists:sum([A || {A, _} <- Ts]),
    if C < 0; C > Hi ->
	    %% cannot hold: the guard is false
	    case G of
		true -> D#d{ unsat = true };
		false -> D;
		_ -> line([{1, -G}], ">=", 1, D)
	    end;
       Ts =:= [] ->
	    %% holds: the guard is true
	    case G of
		true -> D;
		false -> D#d{ unsat = true };
		_ -> line([{1, G}], ">=", 1, D)
	    end;
       G =:= true ->
	    line(Ts, "=", C, D);
       true ->
	    {Dv, D1} = fresh(D),                     %% d <-> sum > c
	    Neg = [{-A, L} || {A, L} <- Ts],
	    D2 = line(Ts ++ [{C + 1, neg(Dv)}], ">=", C + 1, D1),
	    D3 = line(Neg ++ [{Hi - C, Dv}], ">=", -C, D2),
	    case G of
		false ->
		    %% sum != c: d or not d puts it on one side
		    line(Neg ++ [{Hi - C + 1, Dv}], ">=", 1 - C, D3);
		_ ->
		    D4 = line(Ts ++ [{C, -G}], ">=", C, D3),
		    D5 = line(Neg ++ [{Hi - C, -G}], ">=", -C, D4),
		    line(Neg ++ [{Hi - C + 1, G}, {Hi - C + 1, Dv}], ">=", 1 - C, D5)
	    end
    end.

%% min: of the objective; a max is the min of its negation, a constant
%% term (a literal true) only shifts the value and is left out
objective(#bs{ objective = {Dir, Terms, _} }, D) ->
    Sign = case Dir of min -> 1; max -> -1 end,
    {Ts, D1} = lists:mapfoldl(fun({A, L}, Dd) when is_integer(L) ->
				      {Text, Dd1} = term(Sign * A, L, Dd),
				      {Text, Dd1};
				 ({_A, _Const}, Dd) ->
				      {[], Dd}
			      end, D, Terms),
    Note = case Dir of
	       max -> "* max: as min of the negation\n";
	       min -> ""
	   end,
    {[Note, "min: ", Ts, ";\n"], D1};
objective(_Bs, D) ->
    {[], D}.

line(Ts, Op, C, D) ->
    {Text, D1} = lists:mapfoldl(fun({A, L}, Dd) -> term(A, L, Dd) end, D, Ts),
    D1#d{ lines = [[Text, Op, " ", integer_to_list(C), " ;\n"] | D1#d.lines] }.

%% "+3 x4 " / "-3 ~x4 ", the variable numbered on first sight.  A
%% literal is a varp literal (an integer) or a split variable of the
%% dump, {d, K} and its negation {nd, K}
term(A, L, D) ->
    {Neg, Var} = case L of
		     {nd, K} -> {"~", {d, K}};
		     {d, _} -> {"", L};
		     _ when L < 0 -> {"~", -L};
		     _ -> {"", L}
		 end,
    {N, D1} = number(Var, D),
    Sign = if A < 0 -> ""; true -> "+" end,
    {[Sign, integer_to_list(A), " ", Neg, "x", integer_to_list(N), " "], D1}.

neg({d, K}) -> {nd, K};
neg({nd, K}) -> {d, K};
neg(L) -> -L.

number(V, D = #d{ map = Map, n = N }) ->
    case maps:find(V, Map) of
	{ok, M} -> {M, D};
	error -> {N + 1, D#d{ map = Map#{ V => N + 1 }, n = N + 1 }}
    end.

%% a variable of the dump only
fresh(D = #d{ n = N }) ->
    {{d, N + 1}, D#d{ map = (D#d.map)#{ {d, N + 1} => N + 1 }, n = N + 1 }}.
