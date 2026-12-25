%% -*- erlang -*-

Terminals
	symbol cname true false define declare literals assert input output
        order rank degree random identity 
        'EQ' 'NEQ' 'GT' 'GTE' 'LT' 'LTE' 'NONE' 'ONE'
	'and' 'or' 'xor' 'not' 'imp' 'equ' 'A' 'E' 'ALL' 'ANY' 'PARITY'
        'ODD' 'EVEN'
        'SUM' 'PROD' 'implies' 'equivalent'
        '<->' '>>>' '<<<' '..'
        hexnum octnum binnum decnum flonum '\''
	'->' '<<' '>>' '<' '>' '>=' '<=' '==' '!=' ':='
	'&&' '||'
	'(' ')' '[' ']' '{' '}' ',' '.' '&' '*' '+' '-' '~' '!'
	'/' '%' '^' '|' ':' '?' '=' ';'
	'bool' 'char' 'short' 'int' 'long' 'signed' 'unsigned' 
        'float' 'double'
        'circuit' 'in' 'out' 'return'
        'system' 'state' 'init' 'next' 'invariant' 'reach' 'eventually'
        'assume' 'channel' 'send' 'recv' 'when' 'instance' 'import' string
        'meta'
        'min' 'max' 'abs'
	.

Nonterminals
        prologue file system_items system_item qassign
	primary_expr postfix_expr argument_expr_list
	unary_expr unary_operator
	multiplicative_expr additive_expr shift_expr
	relational_expr equality_expr and_expr exclusive_or_expr
	inclusive_or_expr logical_and_expr logical_or_expr
	conditional_expr assignment_expr
	expr constant 
        integer sexpr
        qtype quantifier sym pexpr oexpr odecl odecls ldecl ldecls
        lexpr0 lexpr10 lexpr20 lexpr30 lexpr40 lexpr41 lexpr43 lexpr45 lexpr47 
        lexpr50 lexpr60 lexpr70 lexpr80 lexpr90 lexpr92 
        lexpr lexprs
        definition definition_list
        pdecl pdecls
        assignment_defs assignment_def
        circuit_params circuit_param_decls circuit_param_decl
        circuit_defs circuit_def circuit_head arg_list arg 
        cpdecls cpdecl 
        .

Rootsymbol file.

file  -> prologue definition_list assignment_defs lexpr  : file('$2','$3','$4').
file  -> prologue definition_list assignment_defs : file('$2','$3',true).
file  -> prologue definition_list lexpr  : file('$2',[],'$3').
file  -> prologue definition_list : file('$2',[],undefined).
file  -> prologue assignment_defs lexpr  : file([],'$2','$3').
file  -> prologue assignment_defs : file([],'$2',true).
file  -> prologue lexpr : file([],[],'$2').

prologue -> '$empty' : init().

assignment_defs -> assignment_def : ['$1'].
assignment_defs -> assignment_defs assignment_def : '$1'++['$2'].

assignment_def -> oexpr '=' lexpr ';' : {lop,'=','$1','$3'}.
assignment_def -> cname '(' arg_list ')' ';'  : { cop, str('$1'), '$3'}.
assignment_def -> qassign : '$1'.

%% a quantified assignment, "[A i=0..n-1] s[i] = fa(a[i], b[i], c[i], c[i+1]);"
%% is a constraint that holds for every index (see doc/CIRCUIT.md)
qassign -> quantifier qassign : qassign('$1', '$2').
qassign -> quantifier oexpr '=' lexpr ';' : qassign('$1', {lop,'=','$2','$4'}).
%% a quantified call of a circuit without a return value
qassign -> quantifier cname '(' arg_list ')' ';' :
	      qassign('$1', {constraint, {cop, str('$2'), '$4'}}).

definition_list -> definition : ['$1'].
definition_list -> definition_list definition : '$1'++['$2'].

definition -> 'define' pexpr lexpr ';' : {define,'$2','$3'}.
%% an array, indexed at build time: define K = [1, 2, 3]; K[i]
definition -> 'define' pexpr '=' '[' lexprs ']' ';' : {define,'$2',{array,'$5'}}.
definition -> 'declare' pdecls ';'     : {declare,'$2'}.
definition -> 'literals' ldecls ';'    : {literals,'$2'}.
definition -> 'order' odecls ';'       : {order,'$2'}.
definition -> 'assert' expr ';'        : {assert,'$2'}.
definition -> 'input' sym ';'  : {input,'$2'}.
%% a library file, once; its circuits join this file's definitions
definition -> 'import' sym ';'    : import('$2', line('$1')).
definition -> 'import' cname ';'  : import(str('$2'), line('$1')).
definition -> 'import' string ';' : import(element(3,'$2'), line('$1')).
definition -> 'output' sym ';' : {output,'$2'}.
definition -> circuit_head '{' circuit_defs '}' : circuit_end('$1', '$3').

%% the head registers the name before the body is scanned, so that a
%% circuit can call itself (the scanner marks a known name as cname);
%% a definition of a name the library also has: the file's own wins
circuit_head -> 'circuit' sym circuit_params : circuit_head('$2', '$3').
circuit_head -> 'circuit' cname circuit_params : circuit_head(str('$2'), '$3').
definition -> 'system' sym '{' system_items '}' :
		  {system,'$2',[],'$4',line('$1')}.
definition -> 'system' sym circuit_params '{' system_items '}' :
		  {system,'$2','$3','$5',line('$1')}.

%% a queue between systems, and an instance of a system template,
%% see doc/MODEL_CHECKING.md
definition -> 'channel' sym ':' sexpr ';' :
		  {channel,'$2','$4',1,line('$1')}.
definition -> 'channel' sym ':' sexpr '[' integer ']' ';' :
		  {channel,'$2','$4',value('$6'),line('$1')}.
definition -> 'instance' sym '=' sym ';' :
		  {instance,'$2','$4',[],line('$1')}.
definition -> 'instance' sym '=' sym '(' arg_list ')' ';' :
		  {instance,'$2','$4','$6',line('$1')}.

%% transition system, see doc/MODEL_CHECKING.md
system_items -> system_item : ['$1'].
system_items -> system_items system_item : '$1' ++ ['$2'].

system_item -> 'state' pdecls ';'      : {state,'$2'}.
system_item -> 'input' pdecls ';'      : {input,'$2'}.
system_item -> 'init' lexpr ';'        : {init,'$2'}.
system_item -> 'next' lexpr ';'        : {next,'$2'}.
system_item -> 'invariant' lexpr ';'   : {invariant,'$2'}.
system_item -> 'reach' lexpr ';'       : {reach,'$2'}.
system_item -> 'eventually' lexpr ';'  : {eventually,'$2'}.
system_item -> 'assume' lexpr ';'      : {assume,'$2'}.
%% a macro of the system: inlined into the other items before the
%% step index is added, so 'X and state names in it mean what they
%% mean in the item, and an argument may be a state, push(b, T(a,1))
system_item -> 'define' pexpr lexpr ';' : {define,'$2','$3'}.
system_item -> 'send' sym lexpr ';'    : {send,'$2','$3',true}.
system_item -> 'send' sym lexpr 'when' lexpr ';' : {send,'$2','$3','$5'}.
system_item -> 'recv' sym sym ';'      : {recv,'$2','$3',true}.
system_item -> 'recv' sym sym 'when' lexpr ';' : {recv,'$2','$3','$5'}.

circuit_params -> '(' ')' : [].
circuit_params -> '(' circuit_param_decls ')' : '$2'.

circuit_param_decls -> circuit_param_decl : '$1'.
circuit_param_decls -> circuit_param_decls ';' circuit_param_decl : '$1' ++ '$3'.
    
circuit_param_decl -> cpdecls : [{in,'$1'}].
circuit_param_decl -> 'in' cpdecls : [{in,'$2'}].
circuit_param_decl -> 'out' cpdecls : [{out,'$2'}].
circuit_param_decl -> 'return' cpdecl : [{return,'$2'}].
%% an integer parameter, evaluated at build time: an index, a width
circuit_param_decl -> 'meta' cpdecls : [{meta,'$2'}].

cpdecls -> cpdecl : ['$1'].
cpdecls -> cpdecl '=' lexpr : [{'=','$1','$3'}].
cpdecls -> cpdecls ',' cpdecl : '$1'++['$3'].
cpdecls -> cpdecls ',' cpdecl '=' lexpr : '$1'++[{'=','$3','$5'}].

cpdecl -> pexpr ':' sexpr '/' 'signed'   : {'$1',int,'$3'}.
cpdecl -> pexpr ':' sexpr '/' 'unsigned' : {'$1',uint,'$3'}.
cpdecl -> pexpr ':' sexpr                : {'$1',uint,'$3'}.
cpdecl -> pexpr                          : '$1'.
%% a:32/fixpoint, a:16/fixpoint(4), a/fixpoint(8,8)
cpdecl -> pexpr ':' sexpr '/' symbol                  : qualifier('$5', {'$1',uint,'$3'}).
cpdecl -> pexpr ':' sexpr '/' symbol '(' expr ')'     : qualifier_size('$5', comma_list('$7'), {'$1',uint,'$3'}).
cpdecl -> pexpr '/' symbol '(' expr ')'               : qualifier_args('$3', comma_list('$5'), '$1').
%% a/float, a:32/float: fixed or floating point as --float says
cpdecl -> pexpr ':' sexpr '/' 'float'                 : {'$1',{float,default},'$3'}.
cpdecl -> pexpr '/' 'float'                           : {'$1',{float,default},default}.

circuit_defs -> circuit_def : ['$1'].
circuit_defs -> circuit_defs circuit_def : '$1' ++ ['$2'].

%% oexpr must be output args, lexpr may contain both in and out id's
circuit_def -> 'declare' pdecls ';' : {declare,'$2'}.
%% a macro local to the body, an array of the locals for instance
circuit_def -> 'define' pexpr lexpr ';' : {define,'$2','$3'}.
circuit_def -> 'define' pexpr '=' '[' lexprs ']' ';' : {define,'$2',{array,'$5'}}.
circuit_def -> circuit_head '{' circuit_defs '}' : circuit_end('$1', '$3').
circuit_def -> oexpr '=' lexpr ';' : {lop,'=','$1','$3'}.
circuit_def -> qassign : '$1'.
%% a bare formula in a body is a constraint, it lets a body use
%% quantifiers to build a structure of any width
circuit_def -> lexpr ';' : {constraint,'$1'}.
    
primary_expr -> 'min': <<"min">>.
primary_expr -> 'max': <<"max">>.
primary_expr -> 'abs': <<"abs">>.
primary_expr -> sym  : '$1'.
primary_expr -> constant     : '$1'.
primary_expr -> '(' expr ')' : '$2'.
primary_expr -> '{' expr '}' : {vec,comma_list('$2')}.
    
postfix_expr -> primary_expr : '$1'.
postfix_expr -> postfix_expr '[' expr ']' : {'index','$1','$3'}.
postfix_expr -> postfix_expr '(' ')' : {'call','$1',[]}.
postfix_expr -> postfix_expr '(' argument_expr_list ')' : {'call','$1','$3'}.
postfix_expr -> postfix_expr '.' sym : {'field','$1','$3'}.
postfix_expr -> postfix_expr '->' sym :  {'pointer','$1','$3'}.

argument_expr_list -> assignment_expr : ['$1'].
argument_expr_list -> argument_expr_list ',' assignment_expr : '$1'++['$3'].

unary_expr -> postfix_expr : '$1'.
unary_expr -> unary_operator unary_expr : {op,'$1','$2'}.

unary_operator -> '+' : 'pos'.
unary_operator -> '-' : 'neg'.
unary_operator -> '~' : 'bnot'.
unary_operator -> '!' : 'not'.

multiplicative_expr -> unary_expr : '$1'.
multiplicative_expr -> multiplicative_expr '*' unary_expr : {op,'mul','$1','$3'}.
multiplicative_expr -> multiplicative_expr '/' unary_expr : {op,'div','$1','$3'}.
%% a type as a function argument, wrap(E, 32/unsigned), fits(E, 32/float);
%% 32/fixpoint(8) and float754(8,23) are a division and a call, the
%% function reads them as a type (varp_formula:type_arg/2)
multiplicative_expr -> multiplicative_expr '/' 'signed'   : {type,int,'$1'}.
multiplicative_expr -> multiplicative_expr '/' 'unsigned' : {type,uint,'$1'}.
multiplicative_expr -> multiplicative_expr '/' 'float'    : {type,{float,default},'$1'}.
multiplicative_expr -> multiplicative_expr '%' unary_expr : {op,'rem','$1','$3'}.

additive_expr -> multiplicative_expr : '$1'.
additive_expr -> additive_expr '+' multiplicative_expr : {op,'add','$1','$3'}.
additive_expr -> additive_expr '-' multiplicative_expr : {op,'sub','$1','$3'}.

shift_expr -> additive_expr : '$1'.
shift_expr -> shift_expr '<<' additive_expr : {op,'shl','$1','$3'}.
shift_expr -> shift_expr '>>' additive_expr : {op,'shr','$1','$3'}.

relational_expr -> shift_expr : '$1'.
relational_expr -> relational_expr '<' shift_expr : {op,'lt','$1','$3'}.
relational_expr -> relational_expr '>' shift_expr : {op,'gt','$1','$3'}.
relational_expr -> relational_expr '<=' shift_expr : {op,'lte','$1','$3'}.
relational_expr -> relational_expr '>=' shift_expr : {op,'gte','$1','$3'}.

equality_expr -> relational_expr : '$1'.
equality_expr -> equality_expr '==' relational_expr : {op,'eq','$1','$3'}.
equality_expr -> equality_expr '!=' relational_expr : {op,'neq','$1','$3'}.

and_expr -> equality_expr : '$1'.
and_expr -> and_expr '&' equality_expr : {op,'band','$1','$3'}.

exclusive_or_expr -> and_expr : '$1'.
exclusive_or_expr -> exclusive_or_expr '^' and_expr : {op,'bxor','$1','$3'}.

inclusive_or_expr -> exclusive_or_expr : '$1'.
inclusive_or_expr -> inclusive_or_expr '|' exclusive_or_expr :{op,'bor','$1','$3'}.

logical_and_expr -> inclusive_or_expr : '$1'.
logical_and_expr -> logical_and_expr '&&' inclusive_or_expr : {op,'and','$1','$3'}.

logical_or_expr -> logical_and_expr : '$1'.
logical_or_expr -> logical_or_expr '||' logical_and_expr : {op,'or','$1','$3'}.

conditional_expr -> logical_or_expr : '$1'.
conditional_expr -> logical_or_expr '?' logical_or_expr ':' conditional_expr :
			{op,'ite','$1','$3','$5'}.

assignment_expr -> conditional_expr : '$1'.
assignment_expr -> conditional_expr '..' conditional_expr :
		       {'range', '$1', '$3'}.
assignment_expr -> unary_expr '=' assignment_expr : {op,'=','$1','$3'}.

expr -> assignment_expr : '$1'.
expr -> expr ',' assignment_expr : {op,',', '$1', '$3'}.

constant -> hexnum : hex('$1').
constant -> octnum : oct('$1').
constant -> decnum : dec('$1').
constant -> binnum : bin('$1').
constant -> flonum : flo('$1').


%%  'A' 'E' 
%% FIXME symbols below as ids!
%% 'EQ' 'NEQ' 'GT' 'GTE' 'LT' 'LTE' 'NONE' 'ONE'
%% 'and' 'or' 'xor' 'not' imp equ 'ALL' 'ANY' 'true' 'false'

%%
%% Logical stuff
%%

integer -> binnum : '$1'.
integer -> octnum : '$1'.
integer -> decnum : '$1'.
integer -> hexnum : '$1'.

%%
%% Formulas
%%
qtype -> 'E' '!'  : 'ONE'.
qtype -> 'E'      : 'ANY'.
qtype -> 'A'      : 'ALL'.
qtype -> 'ALL'    : op('$1').
qtype -> 'ANY'    : op('$1').
qtype -> 'ONE'    : op('$1').
qtype -> 'NONE'   : op('$1').
qtype -> 'EQ'     : op('$1').
qtype -> 'NEQ'    : op('$1').
qtype -> 'GT'     : op('$1').
qtype -> 'GTE'    : op('$1').
qtype -> 'LT'     : op('$1').
qtype -> 'LTE'    : op('$1').
qtype -> 'SUM'    : op('$1').
qtype -> 'PROD'   : op('$1').
qtype -> 'PARITY' : op('$1').
qtype -> 'ODD'    : op('$1').
qtype -> 'EVEN'   : op('$1').
    
quantifier -> '[' 'ALL' ']'    : op('$2').
quantifier -> '[' 'ANY' ']'    : op('$2').
quantifier -> '[' 'NONE' ']'   : op('$2').
quantifier -> '[' 'ONE'  ']'   : op('$2').
quantifier -> '[' 'SUM' ']'    : op('$2').
quantifier -> '[' 'PROD' ']'   : op('$2').
quantifier -> '[' 'PARITY' ']' : op('$2').
quantifier -> '[' 'ODD' ']'    : op('$2').
quantifier -> '[' 'EVEN' ']'   : op('$2').
quantifier -> '[' 'E' ']'     : 'ANY'.
quantifier -> '[' 'E' '!' ']' : 'ONE'.
quantifier -> '[' 'A' ']'     : 'ALL'.
quantifier -> '[' qtype expr ']' : {'$2',comma_list('$3')}.

%% Declaration of symbols
pdecl -> pexpr ':' sexpr '/' 'signed'   : {'$1',int,'$3'}.
pdecl -> pexpr ':' sexpr '/' 'unsigned' : {'$1',uint,'$3'}.
pdecl -> pexpr ':' sexpr                : {'$1',uint,'$3'}.
pdecl -> pexpr                          : '$1'.
%% "declare t:4 /visible;" in a circuit body: the local stays in the
%% symbol table and shows in models
pdecl -> pexpr ':' sexpr '/' 'signed' '/' symbol   : visible('$7', {'$1',int,'$3'}).
pdecl -> pexpr ':' sexpr '/' 'unsigned' '/' symbol : visible('$7', {'$1',uint,'$3'}).
pdecl -> pexpr ':' sexpr '/' symbol                : qualifier('$5', {'$1',uint,'$3'}).
pdecl -> pexpr '/' symbol                          : visible('$3', '$1').
%% fixed point: "X:32/fixpoint" (half the bits are fraction, see
%% --fixpoint), "X:16/fixpoint(4)" (4 fraction bits), "X/fixpoint(8,8)"
%% (8 integer and 8 fraction bits)
pdecl -> pexpr ':' sexpr '/' symbol '(' expr ')'   : qualifier_size('$5', comma_list('$7'), {'$1',uint,'$3'}).
pdecl -> pexpr '/' symbol '(' expr ')'             : qualifier_args('$3', comma_list('$5'), '$1').
%% "X:32/float" and "X/float": fixed or floating point, --float says
%% which (and the width of the bare form)
pdecl -> pexpr ':' sexpr '/' 'float'               : {'$1',{float,default},'$3'}.
pdecl -> pexpr '/' 'float'                         : {'$1',{float,default},default}.

pdecls -> pdecl : ['$1'].
pdecls -> pdecls ',' pdecl : '$1'++['$3'].

ldecls -> ldecl : ['$1'].
ldecls -> ldecls ',' ldecl : '$1'++['$3'].

ldecl -> sym : '$1'.

odecls -> odecl : ['$1'].
odecls -> odecls ',' odecl : '$1'++['$3'].

odecl -> rank       : 'rank'.
odecl -> '+' rank   : '+rank'.
odecl -> '-' rank   : '-rank'.
odecl -> degree     : 'degree'.
odecl -> '+' degree : '+degree'.
odecl -> '-' degree : '-degree'.

odecl -> random         : 'random'.
odecl -> '+' random     : '+random'.
odecl -> '-' random     : '-random'.

odecl -> identity       : 'identity'.
odecl -> '+' identity   : '+identity'.
odecl -> '-' identity   : '-identity'.

odecl -> oexpr      : '$1'.
    
%% bit collection
oexpr -> pexpr                          : '$1'.
oexpr -> pexpr '[' expr ']'             : {bitindex,'$1','$3'}.
oexpr -> pexpr '[' expr ':' expr ']'    : {bitrange, '$1', '$3', '$5', 1}.
oexpr -> pexpr '[' expr ':' expr ':' expr ']'  : 
	     { bitrange, '$1', '$3', '$5', '$7'}.
oexpr -> pexpr ':' sexpr '/' 'signed'   : {int,'$3','$1'}.
oexpr -> pexpr ':' sexpr '/' 'unsigned' : {uint,'$3','$1'}.
%% "X:32/fixpoint = ...", "X:16/fixpoint(4) = ...".  Not "X/fixpoint(8,8)
%% = ...": a formula may start with "X / f(1)", that form is declare only
oexpr -> pexpr ':' sexpr '/' symbol               : oqualifier(qualifier('$5', {'$1',uint,'$3'})).
oexpr -> pexpr ':' sexpr '/' symbol '(' expr ')'  : oqualifier(qualifier_size('$5', comma_list('$7'), {'$1',uint,'$3'})).
oexpr -> pexpr ':' sexpr '/' 'float'              : {{float,default},'$3','$1'}.
oexpr -> '!' pexpr                      : {'!', '$2'}.

%%
%% Logic expression
%%

lexpr0 -> integer                   : constant(value('$1')).
lexpr0 -> flonum                    : flo('$1').   %% a fixed point constant
lexpr0 -> true                      : true.
lexpr0 -> false                     : false.
lexpr0 -> '-' lexpr0                : {lop,'neg', '$2'}.
lexpr0 -> 'not' lexpr0              : {lop,'not', '$2' }.
lexpr0 -> '!' lexpr0                : {lop,'not', '$2' }.
lexpr0 -> '~' lexpr0                : {lop,'bnot', '$2' }.
lexpr0 -> '(' lexpr ')'             : '$2'.
lexpr0 -> '{' lexprs '}'            : {vec,'$2'}.
lexpr0 -> 'min' '(' lexpr ',' lexpr ')' : {p,<<"min">>,['$3','$5']}.
lexpr0 -> 'max' '(' lexpr ',' lexpr ')' : {p,<<"max">>,['$3','$5']}.
lexpr0 -> 'abs' '(' lexpr ')' : {p,<<"abs">>,['$3']}.
lexpr0 -> pexpr : '$1'.
%% 'X(a,b) is next(X(a,b)), the value in the following step
lexpr0 -> '\'' pexpr : {p,<<"next">>,['$2']}.
lexpr0 -> quantifier '(' lexprs ')' : {'$1','$3'}.
lexpr0 -> quantifier lexpr0         : {'$1','$2'}.
lexpr0 -> lexpr0 '[' expr ']'           : { bitindex, '$1', '$3'}.
lexpr0 -> lexpr0 '[' expr ':' expr ']'  : { bitrange,'$1','$3','$5', 1}.
lexpr0 -> lexpr0 '[' expr ':' expr ':' expr ']' :
	      { bit_range,'$1','$3','$5','$7'}.

lexpr10 -> lexpr0                 : '$1'.
lexpr10 -> lexpr10 '*' lexpr0     : {lop, 'mul', '$1', '$3'}.
lexpr10 -> lexpr10 '/' lexpr0     : {lop, 'div', '$1', '$3'}.
%% E/unsigned, E/signed, E/float: the same bits read as another type of
%% the same width, cast(E, T) with the width implied
lexpr10 -> lexpr10 '/' 'unsigned' : {p, <<"cast">>, ['$1', {type,uint,same}]}.
lexpr10 -> lexpr10 '/' 'signed'   : {p, <<"cast">>, ['$1', {type,int,same}]}.
lexpr10 -> lexpr10 '/' 'float'    : {p, <<"cast">>, ['$1', {type,{float,default},same}]}.
lexpr10 -> lexpr10 '%' lexpr0     : {lop, 'rem', '$1', '$3'}.

lexpr20 -> lexpr10                : '$1'.
lexpr20 -> lexpr20 '+' lexpr10    : {lop, 'add', '$1', '$3' }.
lexpr20 -> lexpr20 '-' lexpr10    : {lop, 'sub', '$1', '$3' }.

lexpr30 -> lexpr20                : '$1'.
lexpr30 -> lexpr30 '<<' lexpr20   : {lop, 'shl', '$1', '$3'}.
lexpr30 -> lexpr30 '>>' lexpr20   : {lop, 'shr', '$1', '$3'}.
lexpr30 -> lexpr30 '<<<' lexpr20  : {lop, 'rol', '$1', '$3'}.
lexpr30 -> lexpr30 '>>>' lexpr20  : {lop, 'ror', '$1', '$3'}.

lexpr40 -> lexpr30                : '$1'.
lexpr40 -> lexpr40 '<'  lexpr30   : {lop, 'lt', '$1', '$3' }.
lexpr40 -> lexpr40 '<=' lexpr30   : {lop, 'lte', '$1', '$3' }.
lexpr40 -> lexpr40 '>'  lexpr30   : {lop, 'gt', '$1', '$3' }.
lexpr40 -> lexpr40 '>=' lexpr30   : {lop, 'gte', '$1', '$3' }.

lexpr41 -> lexpr40                : '$1'.
lexpr41 -> lexpr41 '==' lexpr40   : {lop, 'eq', '$1', '$3' }.
lexpr41 -> lexpr41 ':=' lexpr40   : {lop, 'alias', '$1', '$3' }.
lexpr41 -> lexpr41 '!=' lexpr40   : {lop, 'neq', '$1', '$3' }.

lexpr43 -> lexpr41                : '$1'.
lexpr43 -> lexpr43 '&' lexpr41    : {lop, 'band', '$1', '$3' }.   

lexpr45 -> lexpr43                : '$1'.
lexpr45 -> lexpr45 '^' lexpr43    : {lop, 'bxor', '$1', '$3' }.

lexpr47 -> lexpr45                : '$1'.
lexpr47 -> lexpr47 '|' lexpr45    : {lop, 'bor', '$1', '$3' }.

lexpr50 -> lexpr47                : '$1'.
lexpr50 -> lexpr50 'and' lexpr47  : {lop, 'and', '$1', '$3' }.
lexpr50 -> lexpr50 '&&'  lexpr47  : {lop, 'and', '$1', '$3' }.

lexpr60 -> lexpr50                  : '$1'.
lexpr60 -> lexpr60 'xor' lexpr50    : {lop, 'xor', '$1', '$3' }.

lexpr70 -> lexpr60                  : '$1'.
lexpr70 -> lexpr70 'or'  lexpr60    : {lop, 'or', '$1', '$3' }.
lexpr70 -> lexpr70 '||'  lexpr60    : {lop, 'or', '$1', '$3' }.

lexpr80 -> lexpr70                  : '$1'.
lexpr80 -> lexpr80 '->'  lexpr70    : {lop, 'imp', '$1', '$3' }.
lexpr80 -> lexpr80 'imp' lexpr70    : {lop, 'imp', '$1', '$3' }.
lexpr80 -> lexpr80 'implies' lexpr70 : {lop, 'imp', '$1', '$3' }.

lexpr90 -> lexpr80                  : '$1'.
lexpr90 -> lexpr90 'equ' lexpr80    : {lop, 'equ', '$1', '$3' }.
lexpr90 -> lexpr90 'equivalent' lexpr80 : {lop, 'equ', '$1', '$3' }.
lexpr90 -> lexpr90 '<->' lexpr80    : {lop, 'equ', '$1', '$3' }.

lexpr92 -> lexpr90 : '$1'.
lexpr92 -> lexpr90 '?' lexpr90 ':' lexpr90 : {lop,'ite','$1','$3','$5'}.

lexpr -> lexpr92                    : '$1'.

lexprs -> lexpr ',' lexprs : ['$1' | '$3'].
lexprs -> lexpr : ['$1'].

sexpr -> '(' expr ')' : '$2'.
sexpr -> integer  : value('$1').
sexpr -> 'bool' : 1.
sexpr -> 'char' : machine_sizeof(char).
sexpr -> 'short' : machine_sizeof(short).
sexpr -> 'long' : machine_sizeof(long).
sexpr -> 'int' : machine_sizeof(int).
sexpr -> 'float' : machine_sizeof(float).
sexpr -> 'double' : machine_sizeof(double).
sexpr -> sym : '$1'.

pexpr -> sym               : { p, '$1', []}.
pexpr -> sym '(' ')'       : { p, '$1', []}.
pexpr -> sym '(' expr ')'  : { p, '$1', comma_list('$3')}.
pexpr -> cname '(' arg_list ')'  : { cop, str('$1'), '$3'}.

arg_list -> '$empty' : [].
arg_list -> arg : ['$1'].
arg_list -> arg_list ',' arg : '$1'++['$3'].

arg -> lexpr : '$1'.
arg -> sym '=' lexpr : {'=','$1','$3'}.

sym -> 'A'        : note_symbol(<<"A">>, line('$1')).
sym -> 'E'        : note_symbol(<<"E">>, line('$1')).
sym -> symbol     : str('$1').
sym -> 'next'     : <<"next">>.

Erlang code.

-include("varp.hrl").
-import(lists, [map/2, member/2]).

-export([symbol_table/0]).

bin({binnum,_Line,"0b"++Val}) -> {const,list_to_integer(Val,2)}.
oct({octnum,_Line,Val}) -> {const,list_to_integer(Val,8)}.
hex({hexnum,_Line,"0x"++Val}) -> {const,list_to_integer(Val,16)};
hex({hexnum,_Line,"0X"++Val}) -> {const,list_to_integer(Val,16)}.
dec({decnum,_Line,Val}) -> {const,list_to_integer(Val)}.
%% 1.5, 2.5e3 and 1e5 (list_to_float wants a point)
flo({flonum,_Line,Val}) ->
    case lists:member($., Val) of
	true -> {const,list_to_float(Val)};
	false ->
	    [Mant,Exp] = string:split(Val, "e"),
	    {const,list_to_float(Mant ++ ".0e" ++ Exp)}
    end.

visible({symbol,_Ln,<<"visible">>}, Decl) -> {visible, Decl};
visible({symbol,Ln,Other}, _Decl) ->
    return_error(Ln, io_lib:format("unknown declaration qualifier /~s, "
				   "expected /signed, /unsigned, /float "
				   "or /visible", [Other])).

%% /visible or /fixpoint after a size: the fraction width of a bare
%% /fixpoint is settled when the declaration is built (--fixpoint)
qualifier({symbol,_Ln,<<"visible">>}, Decl) -> {visible, Decl};
qualifier({symbol,_Ln,<<"fixpoint">>}, {P,uint,Size}) -> {P,{fix,default},Size};
%% X:32/float754: the standard format of the size, (8,23) for 32
qualifier({symbol,_Ln,<<"float754">>}, {P,uint,Size}) -> {P,{float,default,default},Size};
qualifier({symbol,Ln,Other}, _Decl) ->
    return_error(Ln, io_lib:format("unknown declaration qualifier /~s, "
				   "expected /signed, /unsigned, /fixpoint, "
				   "/float754, /float or /visible", [Other])).

%% X:16/fixpoint(4): the size is given, 4 bits of it are fraction;
%% X:32/float754(23): 23 fraction bits, the rest but the sign exponent
qualifier_size({symbol,_Ln,<<"fixpoint">>}, [F], {P,uint,Size}) ->
    {P,{fix,F},Size};
qualifier_size({symbol,_Ln,<<"float754">>}, [M], {P,uint,Size}) ->
    {P,{float,default,M},Size};
qualifier_size({symbol,Ln,Other}, Args, _Decl) ->
    return_error(Ln, io_lib:format("unknown declaration qualifier /~s/~w",
				   [Other, length(Args)])).

%% a declaration {P,Type,Size} as the typed left hand side {Type,Size,P}
%% of an assignment; /visible has no meaning there
oqualifier({P,Type,Size}) -> {Type,Size,P};
oqualifier({visible,{{p,_,_},_,_}}) ->
    return_error(0, "/visible is for declare, not an assignment").

%% X/fixpoint(8,8): 8 integer bits and 8 fraction bits
qualifier_args({symbol,_Ln,<<"fixpoint">>}, [I,F], P) ->
    Size = case {I,F} of
	       {{const,Iv},{const,Fv}} -> Iv+Fv;
	       _ -> {op,'add',I,F}
	   end,
    {P,{fix,F},Size};
%% X/float754(8,23): 8 exponent bits and 23 fraction bits, plus the sign
qualifier_args({symbol,_Ln,<<"float754">>}, [E,M], P) ->
    Size = case {E,M} of
	       {{const,Ev},{const,Mv}} -> 1+Ev+Mv;
	       _ -> {op,'add',{const,1},{op,'add',E,M}}
	   end,
    {P,{float,E,M},Size};
qualifier_args({symbol,Ln,Other}, Args, _P) ->
    return_error(Ln, io_lib:format("unknown declaration qualifier /~s/~w",
				   [Other, length(Args)])).

circuit_head(Name, Params) ->
    varp_formula:add_circuit_def({circuit, Name, Params, []}),
    {Name, Params}.

circuit_end({Name, Params}, Defs) ->
    varp_formula:add_circuit_def({circuit, Name, Params, Defs}).

str({symbol,Ln,Name}) -> note_symbol(Name,Ln), Name;
str({cname,Ln,Name}) -> note_symbol(Name,Ln), Name.

%% Record where and how often every symbol occurs in the source.
%% varp:parse/3 picks the table up afterwards and it ends up in the
%% 'syms' section, where it is used to point at the line of a
%% diagnostic and to tell a typo (used once) from a real variable.
note_symbol(Name, Ln) ->
    case get(?SYMBOL_TABLE) of
	undefined ->
	    ok;
	T ->
	    case maps:find(Name, T) of
		{ok,{N,L0}} ->
		    put(?SYMBOL_TABLE, T#{ Name => {N+1,L0} });
		error ->
		    put(?SYMBOL_TABLE, T#{ Name => {1,Ln} })
	    end
    end,
    Name.

%% A quantified assignment is the constraint "target equals value" for
%% every index.  The target is written like an assignment target
%% (oexpr) and becomes the value form of the same thing.
qassign(Q, {constraint, Body}) ->
    {constraint, {Q, Body}};
qassign(Q, {lop,'=',OExpr,LExpr}) ->
    {constraint, {Q, {lop,eq,oexpr_value(OExpr),LExpr}}}.

oexpr_value({'!',P}) -> {lop,'not',P};
oexpr_value(P) -> P.   %% pexpr, bitindex and bitrange are values too

import(Name, Line) ->
    case varp_lib:import(Name) of
	ok -> {import, Name};
	{error, {no_such_library_file, Base}} ->
	    return_error(Line, io_lib:format("no library file ~s", [Base]));
	{error, Reason} ->
	    return_error(Line, io_lib:format("import ~s failed: ~p", [Name, Reason]))
    end.

%% expand system definitions and pick the default formula
file(Defs0, Assigns, Formula) ->
    %% what was imported while scanning comes first: circuits, and
    %% the systems (expanded) and other definitions of the imported
    %% files; a circuit the file defines itself shadows the library's
    Own = [N || {circuit,N,_,_} <- Defs0],
    Lib = [D || D <- varp_lib:definitions(),
		case D of
		    {circuit,N,_,_} -> not lists:member(N, Own);
		    _ -> true
		end],
    Defs = Lib ++ Defs0,
    try varp_system:expand_file({Defs, Assigns, Formula})
    catch
	error:{system,Line,Reason} ->
	    return_error(Line, varp_system:format_error(Reason))
    end.

line({_Tag,Ln}) -> Ln;
line({_Tag,Ln,_Val}) -> Ln.

%% the symbol table collected by the most recent parse
symbol_table() ->
    case get(?SYMBOL_TABLE) of
	undefined -> #{};
	T -> T
    end.

op({Op,_Ln})     -> Op.

constant(N) when N >= 0   -> {uint,varp_math:unsigned_size(N),N};
constant(N) when N < 0   -> {int,varp_math:signed_size(N),N}.

value({decnum,_,Num})       -> list_to_integer(Num,10);
value({octnum,_,Num})       -> list_to_integer(Num,8);
value({hexnum,_,"0x"++Num}) -> list_to_integer(Num,16);
value({binnum,_,"0b"++Num}) -> list_to_integer(Num,2).

comma_list({lop,',',A1,A2}) ->
    comma_list(A1) ++ comma_list(A2);
comma_list({op,',',A1,A2}) ->
    comma_list(A1) ++ comma_list(A2);
comma_list(A) ->
    [A].

%% fixme make this flexible
machine_sizeof(char)  ->
    application:get_env(varp, sizeof_char, 8);
machine_sizeof(short) ->
    application:get_env(varp, sizeof_short, 16);
machine_sizeof(int)   ->
    application:get_env(varp, sizeof_int, 32);
machine_sizeof(long)  ->
    application:get_env(varp, sizeof_long, 64);
machine_sizeof(float)  ->
    application:get_env(varp, sizeof_float, 32);
machine_sizeof(double)  ->
    application:get_env(varp, sizeof_double, 64).

%% machine_endian() ->
%%    application:get_enc(varp, endian, little).
init() ->
    varp_formula:init_circuit_def(),
    put(?SYMBOL_TABLE, #{}),
    ok.

