%%% @author Tony Rogvall <tony@rogvall.se>
%%% @copyright (C) 2010, Tony Rogvall
%%% @doc
%%%    Prover interface
%%% @end
%%% Created :  5 Aug 2010 by Tony Rogvall <tony@rogvall.se>

-module(varp).

-export([start/0, start0/0]).
-export([xref/0]).
-export([test/0]).
-export([main/1, run_args/1, run_args/2, file_args/1]).
-export([do_run/3, do_run/4]).
-export([load/2]).   %% sources -> {ok,Assignments,Formula,GOpts}, used by pento_epx
-export([strip_properties/2]).   %% --no-properties, also used by bmc

-export([tokens/1, tokens/2]).
-export([parse/1, parse/2, parse/3]).
-export([scan_file/1]).
-export([remove_comments/1]).
-export([read_file/1]).
-export([file/1, string/1]).
-export([archive_path/1]).
-export([output_model/3, output_model/4]).
-export([do/3]).
-export([empty_sections/0]).
-export([split_sections/1, split_sections/2]).
-export([section_opts/2]).
-export([load_plugins/0]).
-export([no_models/1, combine_result/2]).
-export([load_do/0, load_do/1]).
-export([parse_do/1, parse_do/2]).

-export([load_options/0, load_options/1, load_options/2]).
-export([load_option_list/1, load_option_list/3]).

-export([default_options/0]).
-export([read_timer/1]).
-export([set_local_timeout/2]).
-export([clear_local_timeout/1]).
-export([set_global_timeout/2]).
-export([clear_global_timeout/1]).
-export([is_local_timeout/1]).
-export([is_global_timeout/1]).
-export([is_timeout/1]).
-export([is_timeout_or_was_canceled/1]).
-export([check_timeout_or_cancel/3]).
-export([stat_start/1, stat_summary/1, stat_build_begin/1, stat_build_end/1]).
-export([decision_clause/1, decision_clause/2]).
-export([block_clause/1]).
-export([format_error/1]).
-export([getopts/1]).
-export([getstat/1]).
-export([get_queue/1]).

%% variants
-export([new/0]).
-export([memory/0, memory/1]).
-export([version/0]).
-export([i/0]).
-export([i/1]).
-export([variable_info/2, variable_info_keys/0]).
-export([literal_info/2,  literal_info_keys/0]).
-export([get_latest_binding/1]).
-export([get_bindings_list/2, get_bindings_list/3]).
-export([get_bindings_trail/2]).
-export([get_all_bindings/1]).

-export([get_max_clause_length/1]).
-export([get_number_of_variables/1]).
-export([get_number_of_clauses/1]).
-export([get_number_of_dead_clauses/1]).
-export([get_number_of_conflicting_clauses/1]).
-export([get_number_of_bound_variables/1]).
-export([get_number_of_unbound_variables/1]).
-export([get_clause_bcp_counter/1]).
-export([get_clause_bcp_counter/2]).
-export([get_bcp_counter/1]).
-export([get_conflict_counter/1]).

%% utils
-export([vec_create/2, vec_create/3]).
-export([vec_step/2]).
-export([vec_extend/3]).
-export([vec_extend_rand/3]).
-export([vec_extend_friend/4]).
-export([vec_is_bound/2]).
-export([vec_value/2]).
-export([vec_bind/2]).
-export([vtl/3]).
-export([intersect/1, intersect/2]).
-export([install_bindings/2, install_bindings/3]).
-export([import_facts/2, import_clauses/2, resolve/2]).
-export([vec_sat/2, vec_sat/5, vec_sat/6, vec_sat/7, vec_sat/8]).
-export([vec_sat_lap/5]).

-export([get_marked/1]).
-export([intersect_var/3]).
-export([intersect_var0/4]).
-export([make_friend_map/1]).
-export([order_all/1, phase_all/1]).
-export([find_decl/2, find_decl/3]).
-export([add_decls/3]).
-export([one_model/1]).

-define(BINDING_AS_TUPLE, true).

-include_lib("stdlib/include/zip.hrl").

-include("varp.hrl").

-type variable() :: varp_nif:variable().
-type literal() :: varp_nif:literal().
-type symbol() :: varp_nif:symbol().
-type varp() :: varp_nif:varp().

-type uvec() :: {'uint',Size::psize(),[literal()]}.
-type ivec() :: {'int',Size::psize(),[literal()]}.
-type bvec() :: {'bit',Size::psize(),[literal()]}.
-type pbits() :: uvec()|ivec()|bvec()|{bool,literal()}.

-type pred()  :: {p,Name::atom(),[index()]}.
-type index() :: integer() | atom() | [integer()|atom()] | func().
-type func()  :: {f,Name::atom(),[index()]}.

-type var() :: pred() |
	       {uint,Size::psize(),pred()} |
	       {int,pred(),Size::psize(),Pos::integer()} |
	       {bit,pred(),Size::psize(),Pos::integer()}.

-type plit() ::
	#{ {atom(),ptype(),psize()} => literal()|[literal()] }.

-export_type([varp/0]).
-export_type([variable/0, literal/0, symbol/0]).
-export_type([uvec/0, ivec/0, bvec/0, pbits/0]).
-export_type([pred/0, index/0, func/0]).
-export_type([var/0]).
-export_type([plit/0]).	   


-record(stat,
	{
	 clause_n_counter,
	 clause_2_counter,
	 clause_3_counter,
	 clause_d_counter,
	 bcp_count,
	 conflict_count,
	 bound,
	 clauses,
	 dead_clauses
	}).

global_options() ->
    [
     # { long => "list-plugins",
	 key => list_plugins,
	 spec => {enum,[?BOOL]},
	 default => false,
	 description => "List avaiable plugins"
       },
     # { long => "icase",
	 key => icase,
	 spec => {enum,[?BOOL]},
	 default => false,
	 short => "i",
	 description => "Case insensitive keywords and variables."
       },
     #{ long => "lib",
	key => lib,
	spec => {multiple,string},
	default => [],
	description => "Circuit library directory, searched for <name>.varp "
	    "when an unknown circuit is called (default lib/default)."
       },
     #{ long => "pa",
	key => pa,
	spec => {multiple,string},
	default => [],
	description => "Add a directory to the code path, for the module of "
	    "an output declaration."
       },
     #{ long => "hex",
	key => hex,
	spec => {enum,[?BOOL]},
	default => false,
	description => "Print unsigned vector values in hex."
       },
     #{ long => "check",
	key => check,
	spec => {enum,[?BOOL]},
	default => false,
	description => "Parse and build only, no search: every symbol used "
	    "without a declaration is an error with its line."
       },
     #{ long => "undeclared",
	key => undeclared,
	spec => {enum,[{"none",none},{"typo",typo},
		       {"once",once},{"all",all}]},
	default => typo,
	description => "Warn about variables used without a declaration:"
	    " never, when one occurs once and looks like a misspelling of"
	    " another (typo), whenever one occurs once, or always."
      },
     #{ long => "phase",
	key => phase,
	spec => {enum,[?BOOL,{"undefined",undefined},{"u",undefined},
		       {"auto",auto}]},
	default => auto,
	description => "Initial phase selection: the value a free variable "
	    "is tried with first. auto is true, and false under bmc, where "
	    "a system model is mostly zeros."
      },
     #{ long => "use-phase",
	key => use_phase,
	spec => {enum,[?BOOL]},
	default => true,
	description => "Use variable phase saving."
      },
     #{ long => "turbo",
	key => turbo,
	spec => {enum,[?BOOL]},
	default => false,
	description => "Use turbo rule."
      },
     #{ long => "starexec",
	key => starexec,
	spec =>  {enum,[?BOOL]},
	default => false,
	description => "Report result in starexec format"
      },
     #{ long => "gui",
	key => gui,
	spec =>  {enum,[?BOOL]},
	default => false,
	description => "Run Varp in GUI mode"
      },
     #{ long => "server",
	key => server,
	spec =>  {enum,[?BOOL]},
	default => false,
	description => "Serve runs from --remote clients over http (varp_remote)"
      },
     #{ long => "port",
	key => port,
	spec =>  integer,
	default => 4242,
	description => "The port --server listens on"
      },
     #{ long => "remote",
	key => remote,
	spec =>  string,
	default => "",
	description => "host[:port] of a varp --server that runs the rest "
	    "of the command line and sends the output back (port 4242)"
      },
     #{ long => "outdir",
	key => outdir,
	spec =>  string,
	default => "",
	description => "Output directory for various output files."
      },
     #{ long => "proof-output",
	key => proof_output,
	spec =>  {enum,
		  [{"none", none},
		   {"user", user},
		   {"text", text},
		   {"binary", binary},
		   {"memory", memory}]},
	default => none,
	description => "Proof output type; memory keeps the log in RAM "
		       "and replays it after the run (varp_proof)."
      },
     #{ long => "proof-file",
	key => proof_file,
	spec => string,
	default => "proof.out",
	description => "Proof output file name."
      },
     #{ long => "lrat",
	key => lrat,
	spec => string,
	default => "",
	description => "Write <base>.cnf and <base>.lrat from the replayed "
		       "proof log (implies --proof-output memory) and check "
		       "them."
      },
     #{ long => "veripb",
	key => veripb,
	spec => string,
	default => "",
	description => "Write <base>.opb and <base>.pbp (VeriPB 2.0) from the "
		       "replayed proof log (implies --proof-output memory)."
      },
     #{ long => "method",
	key => method,
	spec => {enum,
		 [{"collect", collect},
		  {"count", count}]},
	default => collect,
	description => "Count or collect models."
      },
     #{ long => "print",
	short => "p",
	key => print,
	spec => {enum,
		 [?BOOL,
		  {"literal",literal},
		  {"erlang",erlang},
		  {"model",model},
		  {"dimacs",dimacs},
		  {"noresult", noresult}
		 ]},
	default => model,
	description => "Print models when found."
      },
     #{ long => "partial",
	key => partial,
	spec => {enum,[?BOOL]},
	default => false,
	description => "Print partial models when possible."
      },
     #{ long => "compress",
	 short => "g",
	 key => compress,
	 spec => {enum,[?BOOL]},
	 default => false,
	 description => "Compress clauses."
       },
      #{ long => "seed",
	 key => seed,
	 spec => integer,
	 default => 0,
	 description => "Random seed."
       },
      #{ long => "bump-decay",
	 key => bump_decay,
	 spec => float,
	 default => 0.95,
	 description => "VSIDS activity decay per conflict (0.9-0.99), 0 uses the order list."
       },
      #{ long => "assoc",
	 key => assoc,
	 spec => {enum,
		  [{"left",left},
		   {"right",right},
		   {"balanced",balanced},
		   {"none", none}
		  ]},
	 default => none,
	 description => "How any/all (and a chain of || or && under --flat) "
		        "are built: none is one n-ary gate, left/right a "
		        "chain of binary gates, balanced a tree."
       },
      #{ long => "adder",
	 key => adder,
	 spec => {enum,
		  [{"plain",plain},
		   {"fast",fast}
		  ]},
	 default => plain,
	 description => "Specify style of adder to use."
       },
      #{ long => "ops",
	 key => ops,
	 spec => {enum,
		  [{"builtin",builtin},
		   {"lib",lib},
		   {"pb",pb}
		  ]},
	 default => builtin,
	 description => "Build the arithmetic and comparison operators from "
	     "the circuit library (lib) or the built in encoders (builtin); "
	     "pb builds every linear expression as one column tree."
       },
      #{ long => "rules",
	 key => rules,
	 spec => {enum,[?BOOL]},
	 default => true,
	 description => "Under --ops pb, a linear comparison is a rule in "
	     "the solver (sum a_i*l_i >= c, propagated and explained there) "
	     "rather than a sign tree of clauses."
       },
      #{ long => "eq",
	 key => eq,
	 spec => {enum,[{"tree",tree},{"rule",rule},{"channel",channel}]},
	 default => rule,
	 description => "Under --ops pb with --rules, an equality is a "
	     "rule in the solver with the column propagator (rule), its "
	     "column tree of clauses (tree), or the tree and two bounding "
	     "rules on the same literals (channel)."
       },
      #{ long => "locals",
	 key => locals,
	 spec => {enum,[?BOOL]},
	 default => false,
	 description => "Keep the locals of circuit instances (op_add#1.C) "
	     "in the symbol table, so that models show them."
       },
      #{ long  => "timeout",
	 short => "t",
	 key   => timeout,
	 spec  => {union,[float,{enum,[{"infinity",infinity}]}]},
	 default => infinity,
	 description => "Max time to run in seconds"
       },
      #{ long => "carry",
	 key => carry,
	 spec => {enum,[?BOOL,{"ignore",ignore}]},
	 default => ignore,
	 description => "How to handle carry in addition."
       },
      #{ long => "borrow",
	 key => borrow,
	 spec => {enum,[?BOOL,{"ignore",ignore}]},
	 default => ignore,
	 description => "How to handle borrow in subtraction."
       },
      #{ long => "overflow",
	 key => overflow,
	 spec => {enum,[?BOOL,{"ignore",ignore}]},
	 default => ignore,
	 description => "How to handle overflow in addition."
       },
      #{ long => "divz",
	 key => divz,
	 spec => {enum,[?BOOL,{"ignore",ignore}]},
	 default => false,
	 description => "How to handle divide by zero."
       },
      #{ long => "inf",
	 key => inf,
	 spec => {enum,[?BOOL,{"ignore",ignore}]},
	 default => ignore,
	 description => "A float754 result that overflows: ignore gives the inf pattern, false has no model, true requires one."
       },
      #{ long => "underflow",
	 key => underflow,
	 spec => {enum,[?BOOL,{"ignore",ignore}]},
	 default => ignore,
	 description => "A float754 result that is tiny and inexact (any tiny one under --ftz): ignore allows it, false has no model, true requires one."
       },
      #{ long => "ftz",
	 key => ftz,
	 spec => {enum,[?BOOL]},
	 default => false,
	 description => "Flush a float754 result below the normal range to zero (light) instead of rounding it to a subnormal (IEEE)."
       },
      #{ long => "nan",
	 key => nan,
	 spec => {enum,[?BOOL,{"ignore",ignore}]},
	 default => ignore,
	 description => "A float754 result that is not a number (0/0, inf-inf, 0*inf, inf/inf, a NaN operand): ignore gives the NaN pattern, false has no model, true requires one."
       },
      #{ long => "fdivz",
	 key => fdivz,
	 spec => {enum,[?BOOL,{"ignore",ignore}]},
	 default => false,
	 description => "A float754 division by zero: false has no model, ignore gives inf, true requires one."
       },
      #{ long => "fixpoint",
	 key => fixpoint,
	 spec => unsigned,
	 default => 16,
	 description => "Fraction bits of a bare /fixpoint declaration and of a float literal without a fixed point operand (Q16.16)."
       },
      #{ long => "float",
	 key => float,
	 spec => string,
	 default => "float754",
	 description => "The format of a /float declaration: float754, 32/float754, 32/float754(23), float754(8,23), fixpoint, 32/fixpoint(8) or fixpoint(16,16)."
       },
      #{ long => "log",
	 key => log,
	 spec => {enum,
		  [{"debug",?LOG_LEVEL_DEBUG},
		   {"info",?LOG_LEVEL_INFO},
		   {"notice",?LOG_LEVEL_NOTICE},
		   {"warning",?LOG_LEVEL_WARNING},
		   {"error",?LOG_LEVEL_ERROR},
		   {"critical",?LOG_LEVEL_CRITICAL},
		   {"alert",?LOG_LEVEL_ALERT},
		   {"emergency",?LOG_LEVEL_EMERGENCY},
		   {"none",?LOG_LEVEL_NONE}]},
	 default => ?LOG_LEVEL_NONE,
	 description => "Output log level."
       },
      #{ long => "out",
	 short => "o",
	 key => out,
	 spec => string, 
	 default => "",
	 description => "Output file name."
       },
      #{ long => "formula",
	 short => "f",
	 key => formula,
	 spec => {multiple,string},
	 default => [],
	 description => "Command line formula."
       },
      %% Global, not a bmc option: what it changes is what the FILE contributes,
       %% so it has to hold for satisfy, saturate, bt and bj as well. Two
       %% entries, one key -- the option machinery maps a name to a key.
      #{ long => "no-properties",
	 key => no_properties,
	 spec => {enum,[?BOOL]},
	 default => false,
	 description => "Ignore invariant/reach/eventually and use the "
			"transition relation alone, so models can be "
			"generated without the property on top. Any -f is "
			"still conjoined, so -f \"BathLight(1)\" asks for a "
			"run in which that holds."
       },
      #{ long => "runs",
	 key => no_properties,
	 spec => {enum,[?BOOL]},
	 default => false,
	 description => "Alias for --no-properties."
       },
      #{ long => "qtype",
	 key => qtype,
	 spec => {enum,[{"fifo",fifo},{"lifo",lifo},{"recursive",recursive}]},
	 default => lifo,
	 description => "Propagation order: lifo (newest implied literal first),"
	     " fifo (oldest first), or recursive (depth first)."
       },
      #{ long => "hash",
	 key => hash,
	 spec =>  {enum,[?BOOL]},
	 default => false,
	 description => "use clause hash, speed up validate."
       },
      #{ long => "sharing",
	 key => sharing,
	 spec =>  {enum,[?BOOL]},
	 default => true,
	 description => "Build an equal subexpression once (structural sharing)."
       },
      #{ long => "flat",
	 key => flat,
	 spec =>  {enum,[?BOOL]},
	 default => true,
	 description => "Build a chain of || (of &&) as one n-ary gate."
       },
      #{ long => "sum-column",
	 key => sum_column,
	 spec =>  {enum,[?BOOL]},
	 default => true,
	 description => "Build [SUM] as one column adder tree, as wide as "
			"the largest sum, instead of a chain of adders."
       },
      #{ long => "eliminate",
	 key => eliminate,
	 spec =>  {enum,[?BOOL]},
	 default => false,
	 description => "Gaussian elimination over the linear equations of "
			"the top-level conjunction before the build: the "
			"system is replaced by its reduced row echelon form, "
			"so every pivot variable follows from the free ones "
			"by propagation (varp_eliminate)."
       },
      #{ long => "flat-max-length",
	 key => flat_max_length,
	 spec =>  integer,
	 default => 0,
	 description => "Operands per gate under --flat; a longer chain is "
		        "gates of this many, chained (0: no limit)."
       },
      #{ long => "xref",
	 key => xref,
	 spec =>  {enum,[?BOOL]},
	 default => false,
	 description => "enable xref from start."
       },
      #{ long => "version",
	 short => "V", 
	 key => version,
	 spec => string,
	 default => vsn(),
	 description => "Report current version."
       },
     #{ long => "cprof",
	key => cprof,
	spec =>  {enum,[?BOOL]},
	default => false,
	description => "Use Call Count Profiling"
      },
     #{ long => "fprof",
	key => fprof,
	spec =>  {enum,[?BOOL]},
	default => false,
	description => "Use Time Profiling"
      },
     #{ long => "statistics",
	key => statistics,
	spec =>  {enum,[?BOOL]},
	default => false,
	description => "Log the search: a line per interval with conflicts/s, "
		       "learned/s and their mean length, propagations/s, "
		       "decisions/s, bound and fixed variables in percent of "
		       "the ones the build left open, and totals at the end"
      },
     #{ long => "statistics-interval",
	key => statistics_interval,
	spec => float,
	default => 1.0,
	description => "Seconds between statistics lines (0: every check)"
      },
      #{ long => "help",
	 short => "h",
	 key => help,
	 spec => void,
	 default => undefined,
	 description => "This help."
       }
    ].

internal_options() -> %% needed?
    [
     #{ key => meta,
	spec => {set,{string,term}},
	default => #{},
	description => "Internal list of meta variables and values"},
     #{ key => defs,
	spec => {set,{pred,term}},
	default => #{},
	description => "Internal list of all definitions"},
     #{ key => decls,
	spec => {set,{predpat,binary,term}},
	default => #{},
	description => "Internal list of all declarations"},
     #{ key => circuits,
	spec => {set,{binary,{list,term},{list,term}}},
	default => [],
	description => "Internal list of all circuits"},
     #{ key => literals,
	spec => {set,atom},
	default => #{},
	description => "Internal list of all literals"},
     #{ key => assert,
	spec => {list,term},
	default => [],  %% list
	description => "Internal list of all assertions"},
     #{ key => input,
	spec => {list,term},
	default => [],  %% list
	description => "Internal list of input modules"},
     #{ key => output,
	spec => {list,term},
	default => [],  %% list
	description => "Internal list of output modules"},
     #{ key => syms,
	spec => map,
	default => #{},  %% map
	description => "Internal map of symbols" },
     #{ key => file,
	spec => string,
	default => "*internal*",
	description => "Internal name of the file being built" }
    ].

xref() ->
    {ok, _XPid} = xref:start(x, []),
    xref:add_release(x, code:lib_dir(), {name, otp}),
    xref:add_application(x, code:lib_dir(varp)),
    Res = xref:analyze(x, undefined_functions),
    xref:stop(x),
    Res.

%% Hmm mabe make this a bit more structured?
test() ->
    varp_nif_test:all(),
    varp_circuit:test(),
    %% the varp_arith self test lives in test/varp_arith_tests.erl
    varp_test:all().


vsn() ->
    case application:get_key(varp,vsn) of
	{ok,V} -> V;
	undefined -> "undefined"
    end.

%% call with erl ... -extra "$@"
start() ->
    main(init:get_plain_arguments()).

start0() ->
    %% dummy start for servator when generating application
    application:ensure_all_started(varp),
    ok.

%% ------------------------------------------------------------------
%% The command line
%%
%%   varp [global options] [plugin [options]]* [name=value]* [file]*
%%
%% The arguments give the plugin chain, the bindings and the sources.
%% The sources are the -f formulas, then the files, in order; nothing
%% at all means standard input, and a single archive means every
%% formula in it, one run each.  Every source adds to one set of
%% sections, one list of assignments and one formula, which the chain
%% is run on.
%% ------------------------------------------------------------------
main(Args) ->
    application:ensure_all_started(varp),
    %% --remote host:port sends the rest of the command line to a
    %% varp server (varp_remote) and prints what comes back
    case varp_remote:take_remote(Args) of
	{undefined, _} -> halt(run_args(Args));
	{HostPort, Args1} -> halt(varp_remote:client(HostPort, Args1))
    end.

%% The command line run here; the exit code.  A varp server runs
%% this for its clients, with Local overriding the options of the
%% config file (server => false, or every run would want to serve too).
run_args(Args) ->
    run_args(Args, #{}).

run_args(Args, Local) ->
    try run_args_(Args, Local)
    catch throw:{exit, Code} -> Code
    end.

run_args_(Args, Local) ->
    Plugins = load_plugins(),
    GOptSpec = global_option_spec(),
    GOpts0 = maps:merge(load_options(GOptSpec, default_options()), Local),
    {Do0,Files,GOpts1,Bound} =
	process_args(Args, Plugins, [], [], GOptSpec, GOpts0, []),
    case maps:get(list_plugins, GOpts1, false) of
	false -> ok;
	true ->
	    list_plugins(),
	    throw({exit, 0})
    end,
    [code:add_patha(filename:absname(Dir)) || Dir <- maps:get(pa, GOpts1, [])],
    maps:get(gui, GOpts1, false) andalso gui(Bound),
    case maps:get(server, GOpts1, false) of
	false -> ok;
	true -> throw({exit, varp_remote:server(maps:get(port, GOpts1))})
    end,
    %% an LRAT file needs the log in memory
    GOpts1a = case {maps:get(lrat, GOpts1, "") ++ maps:get(veripb, GOpts1, ""),
		    maps:get(proof_output, GOpts1, none)} of
		  {"", _} -> GOpts1;
		  {_, none} -> GOpts1#{ proof_output => memory };
		  _ -> GOpts1
	      end,
    GOpts = GOpts1a#{ meta => maps:from_list(Bound) },
    Do = case Do0 of
	     [] -> load_do(Plugins);
	     _ -> Do0
	 end,
    put(exit_code, 0),
    case sources(maps:get(formula, GOpts, []), Files) of
	{batch, Type, Archive} ->
	    run_batch(Do, Type, Archive, GOpts);
	Sources ->
	    case load(Sources, GOpts) of
		{ok, Assignments, Formula, GOpts2} ->
		    varp_run(Do, Assignments, Formula, GOpts2);
		{error, _} ->
		    put(exit_code, 1)
	    end
    end,
    get(exit_code).

%% the file arguments of a command line, as process_args finds them
%% (what a remote run has to send along)
file_args(Args) ->
    Plugins = load_plugins(),
    GOptSpec = global_option_spec(),
    GOpts0 = load_options(GOptSpec, default_options()),
    {_Do, Files, _GOpts, _Bound} =
	process_args(Args, Plugins, [], [], GOptSpec, GOpts0, []),
    Files.

gui(Bound) ->
    varp_wx:start(Bound),
    receive quit -> ok end,
    halt(0).

%% [{text,Formula} | {file,File} | stdin] or {batch,Type,Archive}
sources([], []) ->
    [stdin];
sources(Formulas, [File]) ->
    case archive_type(File) of
	undefined -> [{text,F} || F <- Formulas] ++ [{file,File}];
	Type -> {batch, Type, File}
    end;
sources(Formulas, Files) ->
    [{text,F} || F <- Formulas] ++ [{file,F} || F <- Files].

%% ------------------------------------------------------------------
%% Loading the sources
%%
%% A formula file (.varp, or anything not listed below) is parsed, a
%% DIMACS file (.cnf .snf .dimacs) loads as clauses, and a data file
%% (.txt .dat, or any other extension when the formula has declared
%% input modules) goes to the input modules, see varp_input.  When no
%% data file was given the input modules may take their data from the
%% bindings instead.
%% ------------------------------------------------------------------
-record(loaded, { sections = empty_sections(),
		  assignments = [],
		  formula = undefined,
		  meta = #{},
		  data = false }).    %% a data file was loaded

%% -> {ok, Assignments, Formula, GOpts} | {error, Reason}
load(Sources, GOpts) ->
    L0 = #loaded{ meta = maps:get(meta, GOpts, #{}) },
    try load_sources(Sources, L0, GOpts) of
	{ok, L1} ->
	    case load_bindings(L1, GOpts) of
		{ok, L} ->
		    GOpts1 = section_opts(L#loaded.sections,
					  GOpts#{ meta => L#loaded.meta }),
		    {ok, L#loaded.assignments, L#loaded.formula, GOpts1};
		Error ->
		    load_error(Error, GOpts)
	    end;
	Error ->
	    load_error(Error, GOpts)
    catch
	?EXCEPTION(error,Reason,Trace) ->
	    io:format("~s\n", [format_error(Reason)]),
	    ?debug(GOpts, "~p\n", [?GET_STACK(Trace)]),
	    {error, Reason}
    end.

load_error({error, Reason}, _GOpts) ->
    case Reason of
	{no_input_module, File} ->
	    io:format("~s: no input module takes this file, "
		      "the formula has to declare one (input <module>;)\n", [File]);
	{no_such_line, File, N} ->
	    io:format("~s: no line ~w (recno)\n", [File, N]);
	{input, Src} ->
	    io:format("~p: the input module rejected the data\n", [Src]);
	{message_too_long, N, Max} ->
	    io:format("the message has ~w bytes, at most ~w fit\n", [N, Max]);
	{digest_length, N, Want} ->
	    io:format("the digest pattern has ~w nibbles, ~w wanted\n", [N, Want]);
	{digest, {not_hex, C}} ->
	    io:format("'~s' in the digest is not a hex digit or *\n", [C]);
	{_Line, Mod, _Msg} when is_atom(Mod) ->
	    ok;   %% a parse error, printed where it happened
	Other when is_tuple(Other) ->
	    io:format("input: ~p\n", [Other]);
	_ ->
	    ok   %% printed where it happened
    end,
    {error, Reason};
load_error(Error, _GOpts) ->
    {error, Error}.

load_sources([S|Ss], L, GOpts) ->
    case load_source(S, L, GOpts) of
	{ok, L1} -> load_sources(Ss, L1, GOpts);
	Error -> Error
    end;
load_sources([], L, _GOpts) ->
    {ok, L}.

load_source(stdin, L, GOpts) ->
    case read_in() of
	{ok, <<>>} -> {ok, L};
	{ok, Data} -> load_formula("*stdin*", Data, L, GOpts);
	Error -> Error
    end;
load_source({text, Text}, L, GOpts) ->
    load_formula("*command-line*", Text, L, GOpts);
load_source({file, File}, L, GOpts) ->
    case file_kind(File, L) of
	formula -> with_file(File, fun(Data) -> load_formula(File, Data, L, GOpts) end);
	dimacs  -> with_file(File, fun(Data) -> load_dimacs(File, Data, L) end);
	opb -> with_file(File, fun(Data) -> load_opb(File, Data, L) end);
	data    -> load_data(File, L)
    end.

file_kind(File, L) ->
    Inputs = maps:get(input, L#loaded.sections, []),
    case string:lowercase(filename:extension(File)) of
	E when E =:= ".cnf"; E =:= ".snf"; E =:= ".dimacs" -> dimacs;
	E when E =:= ".opb"; E =:= ".pbo" -> opb;
	E when E =:= ".txt"; E =:= ".dat" -> data;
	".varp" -> formula;
	_ when Inputs =/= [] -> data;
	_ -> formula
    end.

with_file(File, Fun) ->
    case read_file(File) of
	{ok, Data} ->
	    Fun(Data);
	{error, Reason} ->
	    io:format("Unable to read file ~s (~w)\n", [File, Reason]),
	    {error, Reason}
    end.

load_formula(Name, Data, L, GOpts) ->
    case parse(Name, Data, GOpts#{ meta => L#loaded.meta }) of
	{ok, {Sections, Assignments, Formula}} ->
	    {ok, add(L, Sections, Assignments, Formula)};
	Error ->
	    Error    %% parse/3 has printed it
    end.

load_dimacs(File, Data, L) ->
    case varp_dimacs:parse(Data) of
	{error, Ln, Reason} ->
	    io:format("~s:~w error: ~p\n", [File, Ln, Reason]),
	    {error, Reason};
	Clauses = {Kind, {_NVars, _NClauses, Sections, _CLs}} when
	      Kind =:= cnf; Kind =:= snf ->
	    {ok, add(L, Sections, [], Clauses)}
    end.

load_opb(File, Data, L) ->
    case varp_opb:parse(Data) of
	{{error, Ln, Reason}, _} ->
	    io:format("~s:~w error: ~p\n", [File, Ln, Reason]),
	    {error, Reason};
	Formula = {Kind, _Clauses} when
	      Kind =:= pbs; Kind =:= pbo ->
	    {ok, add(L, empty_sections(), [], Formula)}
    end.

load_data(File, L) ->
    Inputs = maps:get(input, L#loaded.sections, []),
    case varp_input:file(Inputs, File, L#loaded.meta) of
	{ok, MetaF, Formula} ->
	    {ok, add_input(L#loaded{ data = true }, MetaF, Formula)};
	Error ->
	    Error
    end.

%% no data file: the input modules may read the bindings
load_bindings(L = #loaded{ data = false }, _GOpts) ->
    Inputs = maps:get(input, L#loaded.sections, []),
    case varp_input:bindings(Inputs, L#loaded.meta) of
	{ok, MetaF, Formula} -> {ok, add_input(L, MetaF, Formula)};
	skip -> {ok, L};
	Error -> Error
    end;
load_bindings(L, _GOpts) ->
    {ok, L}.

add(L, Sections, Assignments, Formula) ->
    L#loaded{ sections = append_sections(L#loaded.sections, Sections),
	      assignments = L#loaded.assignments ++ Assignments,
	      formula = join_f('and', L#loaded.formula, Formula) }.

add_input(L, MetaF, Formula) ->
    L#loaded{ meta = maps:merge(L#loaded.meta, maps:from_list(MetaF)),
	      formula = join_f('and', L#loaded.formula, Formula) }.

global_option_spec() ->
    GlobalOptionList = global_options(),
    varp_option:options_spec(GlobalOptionList).

default_options() ->
    varp_option:default_opts(global_options() ++ internal_options()).

load_options() ->
    load_options(default_options()).

load_options(GOpts) ->
    load_options(global_option_spec(), GOpts).

load_options(OptionSpec,GOpts) ->
    case application:get_env(varp, options) of
	undefined -> GOpts;
	{ok,OptionList} ->
	    load_option_list(OptionSpec,GOpts,OptionList)
    end.

load_option_list(OptionList) when is_list(OptionList) ->
    load_option_list(global_option_spec(), default_options(), OptionList).

load_option_list(OptionSpec,OptMap,[{Key,Value}|Opts]) ->
    OptMap1 = varp_option:set_option(Key,Value,OptMap,OptionSpec),
    load_option_list(OptionSpec,OptMap1,Opts);
load_option_list(_OptionSpec,OptMap,[]) ->
    OptMap.


%% load the do config
load_do() ->
    load_do(load_plugins()).

load_do(Plugins) ->
    case application:get_env(varp, do) of
	undefined -> [];
	{ok,Do} ->
	    %% convert all option lists info maps
	    %% for all plugins
	    parse_do_(Do, Plugins, [])
    end.

parse_do(Do) when is_list(Do) ->
    parse_do_(Do, load_plugins(), []).

parse_do(Do, PluginMap) when is_list(Do), is_map(PluginMap) ->
    parse_do_(Do, PluginMap, []).

parse_do_([{P, OptionList}|Ps], PluginMap, Acc) ->
    case maps:get(P, PluginMap, undefined) of
	undefined ->
	    io:format("plugin ~s does not exist\n", [P]),
	    parse_do_(Ps, PluginMap, Acc);
	Mod ->
	    OptionInfoList = Mod:options(),
	    OptionSpec = varp_option:options_spec(OptionInfoList),
	    OptMap = varp_option:default_opts(OptionInfoList),
	    OptMap1 =
		lists:foldl(
		  fun({Key,Value}, Mi) ->
			  try varp_option:set_option(Key,Value,Mi,OptionSpec) of
			      Mj -> Mj
			  catch
			      error:badkey ->
				  io:format("unknown key ~w\n", [Key]),
				  Mi;
			      error:badarg ->
				  io:format("unsupported value ~w for key ~w\n",
					    [Value, Key]),
				  Mi;
			      ?EXCEPTION(error,Error,Trace) ->
				  io:format("~s\n", [format_error(Error)]),
				  io:format("~p\n", [?GET_STACK(Trace)]),
				  halt(1)
			  end
		  end, OptMap, OptionList),
	    parse_do_(Ps, PluginMap, [{Mod, OptMap1}|Acc])
    end;
parse_do_([], _PluginMap, Acc) ->
    lists:reverse(Acc).

list_plugins() ->
    case application:get_env(varp, plugins) of
	undefined -> ok;    
	{ok,Ps} ->	
	    io:format("~-8s ~s\n", ["Short", "Long"]),
	    io:format("~-8s ~s\n", ["--------", "----------"]),
	    lists:foreach(
	      fun({ShortName,LongName,_Mod}) ->
		      io:format("~-8s ~s\n", [ShortName, LongName])
	      end, Ps)
    end.

%% load a map of plugins Name => Module | Atom => Module
load_plugins() ->
    case application:get_env(varp, plugins) of
	undefined -> #{};
	{ok,Ps} ->
	    lists:foldl(
	      fun({ShortName,LongName,Mod},Plugins) ->
		      case load_plugin(Mod) of
			  true ->
			      Plugins#{ ShortName => Mod,
					list_to_atom(ShortName) => Mod,
					LongName => Mod,
					list_to_atom(LongName) => Mod };
			  false ->
			      Plugins
		      end
	      end, #{}, Ps)
    end.
		
load_plugin(Mod) ->
    case code:ensure_loaded(Mod) of
	{module,Mod} ->
	    case erlang:function_exported(Mod, options, 0) of
		false ->
		    io:format("error: options/0 not exported by ~s\n", [Mod]),
		    false;
		true ->
		    true
	    end 
		and
	    case erlang:function_exported(Mod, run, 2) of
		false ->
		    io:format("error: run/2 not exported by ~s\n",[Mod]),
		    false;
		true ->
		    true
	    end;
	{error,Reason} ->
	    io:format("error: unabled to load plugin ~p\n", 
		      [Reason]),
	    false
    end.

%% every formula of an archive, one run each
run_batch(Do, ArchiveType, ArchiveFile, GOpts) ->
    {ok,Fs} = archive_file_list(ArchiveType, ArchiveFile),
    lists:foreach(
      fun(F) ->
	      case load([{file, filename:join(ArchiveFile, F)}], GOpts) of
		  {ok, Assignments, Formula, GOpts1} ->
		      varp_run(Do, Assignments, Formula, GOpts1);
		  {error, _} ->
		      put(exit_code, 1)
	      end
      end, Fs).

%% command line - display errors and exception as well as results
varp_run(Do, Assignments, Formula0, GOpts) ->
    Formula = case maps:get(no_properties, GOpts, false) of
		  true  -> strip_properties(Formula0, GOpts);
		  false -> Formula0
	      end,
    put(exit_code, 0),
    start_cprof(GOpts),
    start_fprof(GOpts),
    try
	case maps:get(check, GOpts, false) of
	    true -> check_run(Assignments, Formula, GOpts);
	    false -> do_run(Do, Assignments, Formula, GOpts)
	end
    of
	Result -> Result
    catch
	?EXCEPTION(error,Error,Trace) ->
	    io:format("~s\n", [format_error(Error)]),
	    %% the erlang stack trace is only useful when debugging varp
	    %% itself, show it with --log=debug; an internal error (a
	    %% missing clause, not a message of ours) names its frame so
	    %% it can be reported without striking out lines
	    Stack = ?GET_STACK(Trace),
	    case internal_error(Error) andalso Stack of
		[{M,F,A,Info}|_] ->
		    io:format("internal error in ~w:~w/~w~s, "
			      "--log debug shows the stack\n",
			      [M, F, arity(A), frame_line(Info)]);
		_ -> ok
	    end,
	    ?debug(GOpts, "~p\n", [Stack]),
	    put(exit_code, 1),
	    ok
    after
	varp_monitor:stop(), %% if started
	stop_cprof(GOpts, false),
	stop_fprof(GOpts, false)
    end.


%% --check: build the formula with undeclared symbols as errors and
%% stop.  Prints the number of variables and clauses when it passes.
check_run(Assignments, Formula, GOpts) ->
    check_run(Assignments, Formula, GOpts#{ undeclared => strict, print => false }, 5).

check_run(Assignments, Formula, GOpts, Retries) ->
    Bs0 = varp_formula:new(GOpts),
    try
	Bs1 = varp_formula:build_assignment_defs(Assignments, Bs0),
	{_, Bs2} = varp_formula:build(varp_eliminate:run(Formula, Bs1), Bs1),
	io:format("% OK ~w variables, ~w clauses\n",
		  [get_number_of_variables(Bs2#bs.vp),
		   varp_nif:getstat(Bs2#bs.vp, number_of_clauses)]),
	{?DONE, [], Bs2}
    catch
	error:{unbound, Var} when Retries > 0, is_binary(Var) ->
	    %% a bound such as k that the command line did not give:
	    %% a check does not care which, take 1
	    io:format("% assuming ~s=1\n", [Var]),
	    Meta = maps:get(meta, GOpts, #{}),
	    check_run(Assignments, Formula,
		      GOpts#{ meta => Meta#{ Var => 1 } }, Retries - 1)
    end.

start_cprof(GOpts) ->
    case maps:get(cprof, GOpts) of
	false ->
	    ok;
	true ->
	    cprof:start()
    end.
    
stop_cprof(GOpts, Analyse) ->
    case maps:get(cprof, GOpts) of
	false ->
	    ok;
	true ->
	    if Analyse ->
		    CProf = cprof:analyse(),
		    display_cprof(CProf);
	       true ->
		    ok
	    end,
	    cprof:stop()
    end.

start_fprof(GOpts) ->
    case maps:get(fprof, GOpts) of
	false ->
	    ok;
	true ->
	    fprof:start(),
	    fprof:trace(start)
    end.

stop_fprof(GOpts, Analys) ->
    case maps:get(fprof, GOpts) of
	false ->
	    ok;
	true ->
	    fprof:trace(stop),
	    if Analys ->
		    %% FIXME output in file...?
		    fprof:profile(),
		    ok = fprof:analyse();
	       true ->
		    ok
	    end,
	    fprof:stop()
    end.    

display_cprof({TCalls,Ms}) ->    
    io:format("total calls: ~w\n", [TCalls]),
    lists:foreach(
      fun({Mod,MCalls,Fs}) when MCalls > 1 ->
	      io:format("  ~s calls: ~w\n", [Mod,MCalls]),
	      lists:foreach(
		fun({{_Mod,Fun,Ari},FCalls}) when FCalls > 1 ->
			io:format("    ~s/~w: ~w\n", [Fun,Ari,FCalls]);
		   (_) ->
			ok
		end, Fs);
	 (_) ->
	      ok
      end, Ms).

%% an error the erlang runtime raised, not one varp reports itself
internal_error(function_clause) -> true;
internal_error(badarg) -> true;
internal_error(badarith) -> true;
internal_error(undef) -> true;
internal_error(if_clause) -> true;
internal_error({badmatch,_}) -> true;
internal_error({case_clause,_}) -> true;
internal_error({badkey,_}) -> true;
internal_error({badmap,_}) -> true;
internal_error(_) -> false.

arity(A) when is_integer(A) -> A;
arity(Args) when is_list(Args) -> length(Args).

frame_line(Info) when is_list(Info) ->
    case lists:keyfind(line, 1, Info) of
	{line,L} -> io_lib:format(" (line ~w)", [L]);
	false -> ""
    end;
frame_line(_) -> "".

format_error(Err) ->
    case Err of
	{unbound,Var} ->
	    VarName = varp_format:format_symbol(Var),
	    ["Variable ", VarName, " is unbound\n"];
	{float_option,Str} ->
	    io_lib:format("--float ~s: expected float754, 32/float754, "
			  "32/float754(23), float754(8,23), fixpoint, "
			  "32/fixpoint(8) or fixpoint(16,16)\n", [Str]);
	{float_size_unknown,Str} ->
	    io_lib:format("X/float needs a width, declare X:32/float or "
			  "put it in --float (~s has none)\n", [Str]);
	{float_size_mismatch,Size,Str} ->
	    io_lib:format("a /float declaration of ~w bits does not fit "
			  "--float ~s\n", [Size, Str]);
	{var_out_of_range,Var} ->
	    VarName = varp_format:format_symbol(Var),
	    ["Variable ",VarName," is out of range\n"];
	{empty_clause, _Where} ->
	    ["Empty clause not allowed\n"];
	{undeclared,Where,Line,Name,false} ->
	    io_lib:format("~s:~w: '~s' is not declared", [Where,Line,Name]);
	{undeclared,Where,Line,Name,Near} ->
	    io_lib:format("~s:~w: '~s' is not declared, did you mean '~s'?",
			  [Where,Line,Name,Near]);
	{unable_to_unify,Name,Was,Is} ->
	    io_lib:format("size ~s is ~w from an earlier argument, "
			  "this argument has ~w bits\n", [Name,Was,Is]);
	{circuit_meta_argument,C,P,V} ->
	    io_lib:format("meta parameter ~s of circuit ~s needs an integer, got ~p\n", [P,C,V]);
	{array_index,P,I,N} ->
	    io_lib:format("~s[~w] is out of range, the array has ~w elements\n", [P,I,N]);
	{not_an_array,P} ->
	    io_lib:format("~s is not an array\n", [P]);
	{circuit_missing_argument,C,P} ->
	    io_lib:format("circuit ~s called without its ~s argument\n", [C,P]);
	{define_argument,T} ->
	    io_lib:format("a define takes integer arguments, ~s is a formula:"
			  " use a circuit\n", [varp_format:format_symbol(T)]);
	{width_mismatch,{bool,1},{Type,N}} ->
	    io_lib:format("a ~w bit ~w value can not be assigned to a "
			  "boolean variable, declare it with a width\n",
			  [N, Type]);
	{arity_mismatch,Var} ->
	    VarName = varp_format:format_symbol(Var),
	    ["Variable ",VarName, " can only have ", "one arity"];
	{bitsize_mismatch,Var} ->
	    VarName = varp_format:format_symbol(Var),
	    ["Variable ",VarName, " can only have one size"];
	{not_a_condition,Op,Left,Right} ->
	    io_lib:format("`~s' needs boolean operands, but the left is ~s and "
			  "the right is ~s.\n"
			  "A vector is a value, not a condition: there is no "
			  "implicit truthiness, so compare it.\n"
			  "  -f \"B(3)\"       is a 4 bit value\n"
			  "  -f \"B(3) == 4\"  is a condition\n"
			  "Note that & | ^ bind looser than == as in C: "
			  "Y == X & M is (Y == X) & M, write Y == (X & M).\n",
			  [Op, operand_kind_str(Left), operand_kind_str(Right)]);
	{not_a_condition,{T,N},Msg} ->
	    io_lib:format("a ~w bit ~w value where a formula is expected: ~s\n",
			  [N, T, Msg]);
	{wrap_type_unknown,Msg} -> [Msg, "\n"];
	{cast_type_unknown,Msg} -> [Msg, "\n"];
	{cast_literal,V,Msg} -> io_lib:format("cast of ~p: ~s\n", [V, Msg]);
	{cast_width,{Kind,K},{T,N},Msg} ->
	    io_lib:format("cast of ~s (~w bits) to ~w bits ~w: ~s\n",
			  [operand_kind_str(Kind), K, N, T, Msg]);
	{wrap_float754,Msg} -> [Msg, "\n"];
	{fits_float754,Msg} -> [Msg, "\n"];
	{type_expected,Other,Msg} ->
	    io_lib:format("~p is not a type; expected ~s\n", [Other, Msg]);
	{fixpoint_to_integer,Kind,Msg} ->
	    io_lib:format("a fixed point value into ~s: ~s\n",
			  [operand_kind_str(Kind), Msg]);
	{float754_to_integer,Kind,Msg} ->
	    io_lib:format("a float754 value into ~s: ~s\n",
			  [operand_kind_str(Kind), Msg]);
	{shift_not_constant,B} ->
	    BStr = varp_format:format_symbol(B),
	    ["Shift value ",BStr," must be constant "];
	_ ->
	    io_lib:format("~p\n", [Err])
    end.

operand_kind_str(boolean)         -> "boolean";
operand_kind_str({Type,Bits})     -> io_lib:format("a ~w bit ~w value",
						   [Bits, Type]);
operand_kind_str(Other)           -> io_lib:format("~p", [Other]).

%%% --no-properties: a file with a system and no formula of its own contributes
%%% {p,<sys>,[k]} -- a reference to its first property. Swap THAT NODE for the
%%% transition relation, wherever the -f conjunction has left it, so the two
%%% compose: `-f "BathLight(1)" --no-properties' asks for a run of the system in
%%% which BathLight holds at step 1.
%%%
%%% Done here rather than in expand_file/1 because the parser calls that and has
%%% no options; done as a substitution rather than a replacement because -f has
%%% already been conjoined by the time the file is read.
strip_properties(Formula, GOpts) ->
    Systems = maps:get(systems, GOpts, []),
    case Systems of
	[] -> Formula;                  % no system: nothing to strip
	_  -> subst_prop(Formula, Systems, <<"k">>)
    end.

subst_prop({p, Name, [B]} = Node, Systems, B) ->
    case prop_owner(Name, Systems) of
	{ok, Info} -> varp_system:runs_formula(Info, B);
	none       -> Node
    end;
subst_prop({lop, Op, L, R}, S, B) ->
    {lop, Op, subst_prop(L, S, B), subst_prop(R, S, B)};
subst_prop({lop, Op, M}, S, B) ->
    {lop, Op, subst_prop(M, S, B)};
subst_prop(Node, _S, _B) ->
    Node.

%% Which system a property macro belongs to. The RUN is over the whole
%% composition, so $all wins when there is one -- otherwise a two-system file
%% would be unrolled as if only one of them stepped.
prop_owner(Name, Systems) ->
    case [I || I <- Systems, varp_system:property_kind(I, Name) =/= false] of
	[] -> none;
	[Info | _] ->
	    case [A || A = #{ name := <<"$all">> } <- Systems] of
		[All | _] -> {ok, All};
		[]        -> {ok, Info}
	    end
    end.

do_run(Do, Formula, GOpts) ->
    do_run(Do, [], Formula, GOpts).
do_run(Do, Assignments, Formula, GOpts) ->
    R = do_run_(Do, Assignments, Formula, GOpts),
    garbage_collect(self(),[{type,major}]),
    R.

%% a driver plugin (bmc) rebuilds the formula itself, so it gets the
%% source and the rest of the chain instead of a clause database
do_run_([{Plugin,Param}|Do], Assignments, Formula, GOpts) when
      Plugin =:= varp_bmc ->
    Plugin:drive(Do, Assignments, Formula, GOpts, Param);
do_run_(Do, Assignments, Formula, GOpts) ->
    T0 = erlang:monotonic_time(),
    Bs0 = varp_formula:new(GOpts),
    S0 = stat(Bs0),
    ?info(Bs0#bs.option, "pass ~p\n", [build]),

    %% an assignment that cannot hold makes the whole formula false,
    %% the same way varp_formula:bld1/2 treats one inside the formula
    {Main,Bs} =
	try varp_formula:build_assignment_defs(Assignments, Bs0) of
	    Bs0_0 ->
		case varp_formula:build(varp_eliminate:run(Formula, Bs0_0),
					Bs0_0) of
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
		{?F, Bs0}
	end,
    S1 = stat(Bs),
    T1 = erlang:monotonic_time(),
    Time = erlang:convert_time_unit(T1-T0,native,microsecond),
    Ts = Time/1000000,
    show_info(S1, S0, Ts, Bs),

    Timeout = maps:get(timeout, GOpts, infinity),
    Bs1 = set_global_timeout(Bs, Timeout),
    Bs2 = Bs1#bs { main = Main },
    stat_start(Bs2),
    case Bs2#bs.proof_fd of
	{memory, _} -> varp_proof:clone(Bs2#bs.proof_fd, Bs2#bs.vp);
	_ -> ok
    end,
    {R,Acc,Bs3} = do(Do,[],Bs2),
    stat_summary(Bs3),
    Method = method(Do),
    case Bs2#bs.proof_fd of
	undefined -> ok;
	user -> ok;
	P = {memory, _} ->
	    %% the replay: every learnt clause checked against the
	    %% formula as built, the refutation marked back to its core
	    Summary = varp_proof:replay(P, Bs3),
	    io:format("% ~s\n", [varp_proof:format_summary(Summary)]),
	    proof_core(P, Summary, Bs3),
	    proof_lrat(P, Summary, Bs3),
	    proof_veripb(P, Summary, Bs3),
	    varp_proof:close(P);
	Fd -> file:close(Fd)
    end,
    Print = varp_nif:getopt(Bs2#bs.vp, print),
    case Print of
	false -> 
	    ok;
	_ ->
	    N = if is_list(Acc) -> length(Acc);
		   is_integer(Acc) -> Acc
		end,
	    if N =:= 0 ->
		    output_partial_model(Bs3,R);
	       true ->
		    ok
	    end,
	    M = case R of
		    ?DONE -> N;
		    ?CONTINUE when N>0 -> N;
		    _ -> R
		end,
	    if Print =:= noresult ->
		    ok;
	       true ->
		    display_result(M, Method, Bs3)
	    end
    end,
    display_objective(R, Bs3),
    {R,Acc,Bs3}.

%% an OPB objective: the best value found, proved optimal when the
%% search ended by itself (bt and bj add the bound between models)
display_objective(R, #bs{ objective = {_, _, Best}, vp = Vp }) when is_integer(Best) ->
    Starexec = varp_nif:getopt(Vp, starexec),
    %% the PB competition's exit codes: 30 optimum, 10 satisfiable
    case R of
	?DONE when Starexec -> put(exit_code, 30), io:format("s OPTIMUM FOUND\n");
	?DONE -> io:format("% OPTIMUM ~w\n", [Best]);
	_ when Starexec -> put(exit_code, 10), io:format("s SATISFIABLE\n");
	_ -> io:format("% BEST ~w\n", [Best])
    end;
display_objective(_R, _Bs) ->
    ok.


%% a driver plugin runs the rest of the chain itself
do([{varp_parallel,Param}|Do],Acc0,Bs) when not is_map_key(chain, Param) ->
    do([{varp_parallel,Param#{chain => Do}}],Acc0,Bs);
do([{Plugin,Param}|Do],Acc0,Bs) ->
    S0 = stat(Bs),
    ?info(Bs#bs.option, "pass ~p\n", [Plugin]),
    T0 = erlang:monotonic_time(),
    try Plugin:run(Bs, Param) of
	{Result,Acc1,Bs1} ->
	    %% io:format("dump (~p)\n", [Plugin]),
	    %% varp_nif_test:dump(Bs1#bs.vp, true),

	    T1 = erlang:monotonic_time(),
	    S1 = stat(Bs1),
	    Time = erlang:convert_time_unit(T1-T0,native,microsecond),
	    Ts = Time/1000000,
	    %% io:format("DO ~s = R=~p, Acc=~p\n", [Plugin,Result,Acc1]),
	    show_info(S1, S0, Ts, Bs1),
	    Acc = combine_result(Acc0,Acc1),
	    case Result of
		?INCONSISTENT ->
		    no_models(Bs1);
		?CANCEL ->
		    {?CANCEL,Acc,Bs1};
		?ERROR ->
		    {?ERROR,Acc,Bs1};
		?DONE ->
		    {?DONE,Acc,Bs1};
		?TIMEOUT ->
		    case is_local_timeout(Bs1) andalso 
			not is_global_timeout(Bs1) of
			true ->
			    do(Do, Acc, Bs1); %% continue
			false ->
			    {?TIMEOUT,Acc,Bs1}
		    end;
		_ when Acc =:= []; Acc =:= 0 ->
		    case one_model(Bs1) of
			false ->
			    do(Do, Acc, Bs1);
			Acc2 ->
			    Acc3 = combine_result(Acc2,Acc),
			    {?DONE,Acc3,Bs1}
		    end;
		_ ->
		    do(Do, Acc, Bs1)
	    end
    catch
	?EXCEPTION(error, Reason, Trace) ->
	    io:format("~s crashed ~p\n", [Plugin, Reason]),
	    io:format("~p\n", [?GET_STACK(Trace)]),
	    error
    end;
do([], Acc, Bs) ->
    {?CONTINUE, Acc, Bs}.

combine_result(N, M) when is_integer(N), is_integer(M) ->
    N+M;
combine_result(Ns,Ms) when is_list(Ns), is_list(Ms) ->
    Ns++Ms;
combine_result(N, Ms) when is_integer(N), is_list(Ms) ->
    N+length(Ms);
combine_result(Ns,M) when is_list(Ns), is_integer(M) ->
    length(Ns)+M.

show_info(S1, S0, Ts, Bs) ->
    ?info(Bs#bs.option, "    | bcp: ~w\n    | clause:n:~w,2:~w,3:~w,d:~w\n    | #clauses:~w, #dead:~w, #conflict:~w\n | time=~.2fs\n",
		      [S1#stat.bcp_count-S0#stat.bcp_count,
		       S1#stat.clause_n_counter - S0#stat.clause_n_counter,
		       S1#stat.clause_2_counter - S0#stat.clause_2_counter,
		       S1#stat.clause_3_counter - S0#stat.clause_3_counter,
		       S1#stat.clause_d_counter - S0#stat.clause_d_counter,
		       S1#stat.clauses,
		       S1#stat.dead_clauses,
		       S1#stat.conflict_count-S0#stat.conflict_count,
		       Ts]),
    ?info(Bs#bs.option,"    | bound: ~w [~w/~w]\n",
	  [S1#stat.bound-S0#stat.bound,
	   S1#stat.bound,
	   get_number_of_variables(Bs#bs.vp)
	  ]).

stat(#bs{vp=Vp}) ->
    #stat { clause_n_counter = get_clause_bcp_counter(Vp,n),
	    clause_2_counter = get_clause_bcp_counter(Vp,2),
	    clause_3_counter = get_clause_bcp_counter(Vp,3),
	    clause_d_counter = get_clause_bcp_counter(Vp,dead),
	    bcp_count        = get_bcp_counter(Vp),
	    conflict_count   = get_conflict_counter(Vp),
	    bound            = get_number_of_bound_variables(Vp),
	    clauses          = get_number_of_clauses(Vp),
	    dead_clauses     = get_number_of_dead_clauses(Vp)
	  }.

%% extract "method" form Do list
method(Do) ->
    case lists:keymember(varp_satisfy,1,Do) of
	true -> satisfy;
	false ->
	    case lists:keymember(varp_falsify,1,Do) of
		true -> falsify;
		false ->
		    case lists:keymember(varp_prove,1,Do) of
			true -> prove;
			false -> none
		    end
	    end
    end.

display_result(N, satisfy, _Bs) when is_integer(N), N>0 ->
    io:format("% ~w\n", [N]);
display_result(N, falsify, _Bs) when is_integer(N), N>0 ->
    io:format("% ~w\n", [N]);
display_result(N, prove,_Bs) when is_integer(N), N>0 ->
    io:format("% FALSE\n", []);
display_result(N, none,_Bs) when is_integer(N), N>0 ->
    io:format("% ~w\n", [N]);
display_result(?INCONSISTENT, satisfy, Bs) ->
    case varp_nif:getopt(Bs#bs.vp, starexec) of
	true ->
	    put(exit_code, 20),
	    io:format("s UNSATISFIABLE\n");
	false ->
	    io:format("% 0\n", [])
    end;
display_result(?INCONSISTENT, falsify, _Bs) ->
    io:format("% 0\n", []);
display_result(?INCONSISTENT,prove,_Bs) ->
    io:format("% TRUE\n", []);
display_result(?INCONSISTENT,none,_Bs) ->
    ok; %% io:format("\n", []);
display_result(?TIMEOUT,_,_Bs) ->
    io:format("% TIMEOUT\n", []);
display_result(?CANCEL,_,_Bs) ->
    io:format("% USER ABORT\n", []);
display_result(?ERROR,_,_Bs) ->
    io:format("% ERROR\n", []);
display_result(?CONTINUE,prove,_Bs) ->
    io:format("% UNKNOWN\n", []);
display_result(?CONTINUE,_,_Bs) ->
    ok. %% io:format("\n", [])


%% check if there is already a "unique" model
one_model(Bs) when Bs#bs.main =:= ?F ->
    false;
one_model(Bs) ->
    NV = get_number_of_variables(Bs#bs.vp),
    NB = get_number_of_bound_variables(Bs#bs.vp),
    if NV =:= NB ->
	    Model = output_model(Bs,false,1),
	    case varp_nif:getopt(Bs#bs.vp, method) of
		collect -> [Model];
		count -> 1
	    end;
       true ->
	    false
    end.

no_models(Bs) ->
    case varp_nif:getopt(Bs#bs.vp, method) of
	collect ->
	    {?INCONSISTENT,[],Bs};
	count -> 
	    {?INCONSISTENT,0,Bs}
    end.

order_decl([]) -> [];
order_decl(Vs) -> order_decl(Vs,[]).

order_decl([Key1,Key2|Vs],Opts) when is_atom(Key1), is_atom(Key2) ->
    order_decl(Vs,[{order,[Key1,Key2]}|Opts]);
order_decl([Key1|Vs],Opts) when is_atom(Key1) ->
    order_decl(Vs,[{order,[Key1]}|Opts]);
order_decl([{order_list,Ls1}|Vs],[{order_list,Ls}|Opts]) ->
    order_decl(Vs, [{order_list,Ls++Ls1}|Opts]);
order_decl([{order_list,Ls1}|Vs],Opts) ->
    order_decl(Vs, [{order_list,Ls1}|Opts]);
order_decl([V|Vs],[{order_list,Ls}|Opts]) when is_tuple(V) ->
    order_decl(Vs, [{order_list,Ls++[V]}|Opts]);
order_decl([V|Vs],Opts) when is_tuple(V) ->
    order_decl(Vs, [{order_list,[V]}|Opts]);
order_decl([],Opts) ->
    case lists:reverse(Opts) of
	[{order_list,L1},{order,K},{order_list,L2}] ->
	    [{sort,K},{first,L1},{last,L2}];
	[{order_list,L1},{order,K}] ->
	    [{sort,K},{first,L1}];
	[{order,K},{order_list,L2}] ->
	    [{sort,K},{last,L2}];
	[{order_list,L1}] ->
	    [{first,L1}];
	[{order,K}] ->
	    [{sort,K}];
	[] ->
	    []
    end.

%% load files and form a conjunction over all files
%% special output format
varp_output([Out | OutputList], Fd, Partial, Model) ->
    {M,F,A} = mfa_arg(Out, output),
    case code:ensure_loaded(M) of
	{module,Mod} ->
	    case erlang:function_exported(Mod, F, length(A)+3) of
		true ->
		    apply(Mod, F, [Fd, Partial, Model]++A);
		false ->
		    varp_output(OutputList, Fd, Partial, Model)
	    end;
	{error,Err} ->
	    io:format("varp_output module error ~p\n", [Err]),
	    varp_output(OutputList, Fd, Partial, Model)
    end;
varp_output([], _Fd, _Partial, _Model) ->
    {error, no_output}.

mfa_arg(Name,Func) when is_binary(Name) ->
    {binary_to_atom(Name),Func,[]};
mfa_arg(M,Func) when is_atom(M) ->
    {M,Func,[]};
mfa_arg({M,F,A},_Func) when is_atom(M), is_atom(F), is_list(A) -> 
    {M,F,A}.

%% possibly emit a model
output_partial_model(Bs, _R) ->
    case varp_nif:getopt(Bs#bs.vp, partial) of
	true ->
	    output_model(Bs,true,0);
	false ->
	    ok
    end.

output_model(Bs,Partial,I) ->
    Flavour = varp_nif:getopt(Bs#bs.vp,print),
    %% --print=literal shows a substituted variable as Y=X when the
    %% representative X has no value
    Model = varp_formula:model(Bs, #{subst => Flavour =:= literal}),
    output_model(Bs,Partial,I,Model).

%% print a model found earlier (the parallel driver prints the
%% winner's models after the race)
output_model(Bs,Partial,I,Model) ->
    output_model_header(Bs,Partial,I),
    Flavour = varp_nif:getopt(Bs#bs.vp,print),
    case Flavour of
	false ->
	    Model;
	_ ->
	    put(meta, Bs#bs.meta), %% access to environment
	    put(defs, Bs#bs.defs), %% the defines, names for an output module
	    put(print_hex, maps:get(hex, Bs#bs.option, false)),
	    case varp_output(Bs#bs.output, user, Partial, Model) of
		{error, no_output} ->
		    varp_formula:print_model(Flavour,I,Partial,Model),
		    Model;
		_ ->
		    Model
	    end
    end.

output_model_header(Bs,Partial,_I) ->
    case get(output_model_header) of
	false ->
	    ok;  %% already outputed or ignored
	_ ->
	    put(output_model_header, false),
	    if Partial -> io:format("PARTIAL\n");
	       Bs#bs.objective =/= undefined ->
		    ok;   %% the verdict comes last, display_objective
	       true ->
		    case varp_nif:getopt(Bs#bs.vp,starexec) of
			true ->
			    put(exit_code, 10),
			    io:format("s SATISFIABLE\n");
			false ->
			    ok
		    end
	    end
    end.

%% fixme analyze the path to see if there are 
%% archive tar/tar.gz/tgz/zip components in the path
%% in such case open the archive and extract the file
%% as binary

-spec archive_path(FileName::string()) ->
			  {file,DirName::string(),FileName::string()} |
			  {archive,Type::gz|zip,Archive::string(),
			   File::string()} |
			  {error,term()}.

archive_path(FileName) ->
    case archive_path_(filename:split(FileName)) of
	{file,Ps1,F} ->
	    {file,fjoin(Ps1),F};
	{archive,Type,Ps1,Fs} ->
	    {archive,Type,fjoin(Ps1),fjoin(Fs)};
	{error,_}=Error -> Error
    end.
     
archive_path_([F]) ->
    {file,[],F};
archive_path_([D|Ds]) ->
    case filelib:is_dir(D) of
	true ->
	    archive_path_(Ds, D);
	false ->
	    case archive_type(D) of
		undefined ->
		    archive_path_(Ds, D);
		Type ->
		    {archive,Type,[D],Ds}
	    end
    end.

archive_path_(Ds, D) ->
    case archive_path_(Ds) of
	{archive,Type,Ds1,Fs} ->
	    {archive,Type,[D|Ds1],Fs};
	{file,Ds1,F} -> 
	    {file,[D|Ds1],F};
	Error={error,_} -> Error
    end.

archive_type(FileName) ->
    archive_type(FileName, [{".tar.gz", tgz},
			    {".tgz",    tgz},
			    {".tar",    tar},
			    {".zip",    zip}]).

archive_type(FileName, [{Sfx,Type}|L]) ->
    case lists:suffix(Sfx, FileName) of
	true -> Type;
	false -> archive_type(FileName, L)
    end;
archive_type(_FileName, []) ->
    undefined.

fjoin([]) -> "";
fjoin(Fs) -> filename:join(Fs).


%% load/parse formulas given on command line like -f "A && B"
empty_sections() ->
    #{ defs=>#{},
       decls=>#{}, 
       circuits => [],
       literals=> #{},
       syms => #{},        %% Name => {Occurrences, FirstLine}
       file => "*internal*",
       order=>[],  
       assert=>[], 
       input=>[], 
       output=>[],
       systems=>[],       %% system_info from varp_system
       times=>#{} }.      %% Sym => position of the time parameter

append_sections(M0=#{ decls:=D0,order:=O0,circuits:=C0,
		      literals:=Ls0,defs:=Ds0,
		      assert:=A0,input:=I0, output:=T0,syms:=S0 },
		M1=#{ decls:=D1,circuits:=C1,order:=O1,literals:=Ls1,defs:=Ds1,
		      assert:=A1,input:=I1, output:=T1,syms:=S1 }) ->
    #{ decls =>maps:merge(D0,D1),  %% must be fixed!
       circuits => C0++C1,
       order => O0++O1, 
       literals =>maps:merge(Ls0,Ls1),
       defs => merge_defs(Ds0, Ds1),
       assert => A0++A1,
       input => I0++I1,
       output => T0++T1,
       file => maps:get(file, M1, maps:get(file, M0, "*internal*")),
       syms => merge_syms(S0,S1),
       systems => maps:get(systems, M0, []) ++ maps:get(systems, M1, []),
       times => maps:merge(maps:get(times, M0, #{}), maps:get(times, M1, #{}))
     }.

%% sum the occurrence counts and keep the earliest line
merge_syms(S0, S1) ->
    maps:fold(
      fun(Name,{N1,L1},Acc) ->
	      case maps:find(Name, Acc) of
		  {ok,{N0,L0}} -> Acc#{ Name => {N0+N1, min(L0,L1)} };
		  error -> Acc#{ Name => {N1,L1} }
	      end
      end, S0, S1).

section_opts(Sections=#{ decls := Decls,
			 order := Order,
			 circuits := Circuits,
			 literals := Literals,
			 defs := Defs,
			 assert := Assert,
			 input := Input,
			 output := Output,
			 syms := Syms },
	     GOpts) ->
    GOpts#{
	   order => order_decl(Order),
	   decls => Decls,
	   circuits => Circuits,
	   defs => Defs,
	   literals => Literals,
	   assert => Assert,
	   input => Input,
	   output => Output,
	   syms => Syms,
	   systems => maps:get(systems, Sections, []),
	   times => maps:get(times, Sections, #{}),
	   file => maps:get(file, Sections, "*internal*")
	  }.

merge_defs(Ds0, Ds1) ->
    maps:fold(
      fun(Key,DefList1,Ds00) ->
	      DefList0 = maps:get(Key,Ds00,[]),
	      maps:put(Key,DefList0++DefList1,Ds00)
      end, Ds0, Ds1).
    
%% conjoin two formulas, from several files or several -f options
join_f(_JoinOp,undefined,B) -> B;
join_f(_JoinOp,A,undefined) -> A;
join_f(JoinOp,A,B) -> {lop,JoinOp,A,B}.

process_args(As=[[$-|_]|_], Plugins, Do, Files, GOptSpec, GOpts, Bound) ->
    {As1,GOpts1,Bound1} = 
	varp_option:process_args(As, GOptSpec, GOpts, Bound),
    process_args(As1,Plugins,Do,Files,GOptSpec,GOpts1,Bound1);
process_args([Arg|As], Plugins, Do, Files, GOptSpec, GOpts, Bound) ->
    case maps:get(Arg, Plugins, undefined) of
	undefined ->
	    case string:split(Arg, "=") of
		[Var,Value] ->
		    MetaValue =
			case varp_option:meta_value(Value) of
			    N when is_number(N) -> N;
			    S -> list_to_binary(S)
			end,
		    process_args(As, Plugins, Do, Files,
				 GOptSpec, GOpts, [{list_to_binary(Var),
						    MetaValue}|
						   Bound]);
		_ ->
		    process_args(As,Plugins,Do,[Arg|Files],
				 GOptSpec,GOpts,Bound)
	    end;
	Mod ->
	    OptionInfoList = Mod:options(),
	    %% '$plugin' lets varp_option print this plugin's help on -h|--help
	    OptionSpec = maps:put('$plugin', Mod,
				  varp_option:options_spec(OptionInfoList)),
	    OptMap = varp_option:default_opts(OptionInfoList),
	    {As1,OptMap1,Bound1} = 
		varp_option:process_args(As, OptionSpec, OptMap, Bound),
	    process_args(As1, Plugins, [{Mod, OptMap1}|Do], Files,
			 GOptSpec,GOpts,Bound1)
    end;
process_args([], _Plugins, Do, Files,_GOptSpec,GOpts,Bound) ->
    {lists:reverse(Do), lists:reverse(Files), GOpts, Bound}.


read_in() ->
    collect_in([]).

collect_in(Acc) ->
    case io:get_line('') of
	eof -> 
	    {ok,list_to_binary(lists:reverse(Acc))};
	Line ->
	    collect_in([Line|Acc])
    end.

file(File) ->
    case read_file(File) of
	{ok,Binary} ->
	    parse(File,Binary);
	Error={error,Reason} ->
	    io:format("Unable to read file ~s (~w)\n",
		      [File, Reason]),
	    Error
    end.

scan_file(File) ->
    scan_file(File,false).
scan_file(File,ICase) ->
    case read_file(File) of
	{ok,Binary} ->    
	    tokens(binary_to_list(Binary),ICase);
	Error={error,Reason} ->
	    io:format("Unable to read file ~s (~w)\n",
		      [File, Reason]),
	    Error
    end.

%% Archive aware file:read
read_file(FileName) ->
    case archive_path(FileName) of
	{file,"",File} ->
	    file:read_file(File);
	{file,Dir,File} ->
	    file:read_file(filename:join(Dir,File));
	{archive,tgz,ArchiveFile,File} ->
	    case file:open(ArchiveFile,[read,compressed,raw,binary]) of
		{ok,Fd} ->
		    case erl_tar:extract({file,Fd},[{files,[File]},memory]) of
			{ok,[{File,Bin}]} ->
			    file:close(Fd),
			    {ok,Bin};
			Error ->
			    Error
		    end;
		Error -> Error
	    end;
	{archive,tar,ArchiveFile,File} ->
	    case file:open(ArchiveFile,[read,binary,raw]) of
		{ok,Fd} ->
		    case erl_tar:extract({file,Fd},[{files,[File]},memory]) of
			{ok,[{File,Bin}]} ->
			    file:close(Fd),
			    {ok,Bin};
			Error ->
			    Error
		    end;
		Error -> Error
	    end;
	{archive,zip,ArchiveFile,File} ->
	    case zip:extract(ArchiveFile,[{file_list,[File]},memory]) of
		{ok,[{File,Bin}]} ->
		    {ok,Bin};
		Error ->
		    Error
	    end
    end.

%% extract member names from archive file
archive_file_list(ArchiveType,ArchiveFile) ->
    case ArchiveType of
	tgz ->
	    case file:open(ArchiveFile,[read,binary,compressed,raw]) of
		{ok,Fd} ->
		    Res = erl_tar:table({file,Fd}),
		    file:close(Fd),
		    Res;
		Error -> Error
	    end;
	tar ->
	    case file:open(ArchiveFile,[read,binary,raw]) of
		{ok,Fd} ->
		    Res = erl_tar:table({file,Fd}),
		    file:close(Fd),
		    Res;
		Error -> Error
	    end;
	zip ->
	    case zip:table(ArchiveFile) of
		{ok,List} ->
		    {ok,zip_names(List)};
		Error ->
		    Error
	    end
    end.

zip_names([#zip_comment{}|L]) -> zip_names(L);
zip_names([#zip_file{name=Name}|L]) ->
    [Name|zip_names(L)];
zip_names([]) ->
    [].

parse(String) ->
    parse("*internal*", String).

parse(Filename, String) ->
    parse(Filename, String, #{}).

parse(Filename, Binary, GOpts) when is_binary(Binary) ->
    parse(Filename, binary_to_list(Binary), GOpts);    
parse(Filename, String, GOpts) ->
    Scan = case maps:get(icase, GOpts, false) of
	       false -> varp_scan;
	       true -> varp_scani
	   end,
    case maps:get(lib, GOpts, []) of
	[] -> ok;
	Dirs -> varp_lib:set_path(Dirs)
    end,
    varp_lib:set_file(Filename),
    Scan:init(remove_comments(String)),
    case varp_parse:parse_and_scan({Scan, one_token, []}) of
	{ok,{Sections,Assignments,Formula}} ->
	    Syms = varp_parse:symbol_table(),
	    %% the declare pass warns with file and line
	    case split_sections(Sections,GOpts#{ syms => Syms, file => Filename }) of
		{ok, SectionMap} ->
		    {ok,{SectionMap#{ syms => Syms, file => Filename },
			 Assignments,Formula}};
		Error ->
		    io:format("~s: Error: ~p\n", [Filename,Error]),
		    Error
	    end;
	Error={error,{Ln,Mod,Why}} when 
	      is_integer(Ln), is_atom(Mod) ->
	    Reason = Mod:format_error(Why),
	    io:format("~s:~w: ~s\n", [Filename,Ln,Reason]),
	    Error;
	Error ->
	    io:format("~s: Error: ~p\n", [Filename,Error]),
	    Error
    end.

split_sections(Sections) ->
    split_sections(Sections,#{}).

split_sections(Sections,GOpts) ->
    split_sections(Sections,empty_sections(),GOpts).

split_sections([{declare,DeclList}|Sections], Map=#{ decls:=Decl0 },GOpts) ->
    %% a dummy bs: the options settle /fixpoint and /float declarations
    Bs = #bs { option = GOpts, meta = maps:get(meta,GOpts,#{}) },
    case add_decls(DeclList, Decl0, Bs) of
	{ok,Decls1} ->
	    %% "declare P(a, time)": the position of the time parameter
	    Times = lists:foldl(
		      fun(D, T) ->
			      {p,Sym,Args} = decl_pexpr(D),
			      case time_position(Args) of
				  false -> T#{ Sym => constant };
				  Pos -> T#{ Sym => Pos }
			      end
		      end, maps:get(times, Map, #{}), DeclList),
	    split_sections(Sections, Map#{ decls => Decls1, times => Times },GOpts);
	Error ->
	    Error
    end;
split_sections([C={circuit,_Name,_Params,_Defs}|Sections], 
	       Map=#{ circuits:=Circuits0 },GOpts) ->
    split_sections(Sections, Map#{ circuits => [C|Circuits0] },GOpts);
split_sections([{system_info,_Name,Info}|Sections], Map, GOpts) ->
    Systems = maps:get(systems, Map, []),
    split_sections(Sections, Map#{ systems => Systems ++ [Info] },GOpts);
split_sections([{order,Order}|Sections],Map=#{ order:=Order0 },GOpts) ->
    split_sections(Sections, Map#{ order => Order0++Order },GOpts);
split_sections([{literals,Ls}|Sections],Map=#{ literals:=Ls0 },GOpts) ->
    Ls1 = maps:from_list([{L,true} || L <- Ls]),
    Ls2 = maps:merge(Ls1,Ls0),
    split_sections(Sections, Map#{ literals => Ls2 },GOpts);
split_sections([{define,{p,P,Ps},Expr}|Sections], Map=#{ defs:=Defs0 },GOpts) ->
    PSym = {P,length(Ps)},
    DefList = maps:get(PSym, Defs0, []),
    Defs1 = maps:put(PSym,DefList++[{Ps,Expr}],Defs0),
    split_sections(Sections, Map#{ defs => Defs1 },GOpts);
split_sections([{assert,Expr}|Sections], Map=#{ assert:=Assert0 },GOpts) ->
    split_sections(Sections, Map#{ assert => Assert0++[Expr] },GOpts);
split_sections([{import,_Name}|Sections], Map, GOpts) ->
    split_sections(Sections, Map, GOpts);   %% its circuits are in the list
split_sections([{input,Name}|Sections], Map=#{ input:=Input0 },GOpts) ->
    split_sections(Sections, Map#{ input => Input0++[Name] },GOpts);
split_sections([{output,Name}|Sections], Map=#{ output:=Output0 },GOpts) ->
    split_sections(Sections, Map#{ output => Output0++[Name] },GOpts);
split_sections([], Map, _GOpts) ->
    {ok, Map}.

add_decls([{visible,D}|Ds], Decls, Bs) ->   %% at the top level all is visible
    add_decls([D|Ds], Decls, Bs);
add_decls([{{p,Sym,Args},PType,SExpr}|Ds], Decls, Bs) ->
    Size = varp_formula:decl_width(PType, SExpr, Bs),
    Type = varp_formula:decl_type(PType, Size, Bs),   %% {fix,default} -> {fix,16}
    warn_odd_width(Sym, Type, Size, Bs),
    add_decls_(Sym, {Type,length(Args),Size}, Ds, Decls, Bs);
%% untyped declaration: "declare X;" is a boolean (1 bit) symbol
add_decls([{p,Sym,Args}|Ds], Decls, Bs) ->
    add_decls_(Sym, {bool,length(Args),1}, Ds, Decls, Bs);
add_decls([], Decls, _Bs) ->
    {ok,Decls}.

%% a fixed or floating point number of 12 or 20 bits is most likely a
%% slip ((8,7) is 16 bits, not 15): the machine formats are 8, 16, 32,
%% 64 ...
warn_odd_width(Sym, Type, Size, Bs) when is_tuple(Type), is_integer(Size) ->
    case Size >= 8 andalso (Size band (Size-1)) =:= 0 of
	true -> ok;
	false ->
	    Syms = maps:get(syms, Bs#bs.option, #{}),
	    Line = case maps:find(Sym, Syms) of
		       {ok,{_N,L}} -> L;
		       error -> 0
		   end,
	    ?warn("~s:~w: warning: ~s is ~w bits, a ~s is usually 8, 16, 32 or 64\n",
		  [maps:get(file, Bs#bs.option, "*internal*"), Line, Sym, Size,
		   case Type of
		       {fix,_} -> "/fixpoint";
		       _ -> "/float754"
		   end])
    end;
warn_odd_width(_Sym, _Type, _Size, _Bs) ->
    ok.

decl_pexpr({visible,D}) -> decl_pexpr(D);
decl_pexpr({P={p,_,_},_Type,_Size}) -> P;
decl_pexpr(P={p,_,_}) -> P.

%% the index of the "time" parameter, 0 based, or false
time_position(Args) ->
    time_position(Args, 0).
time_position([<<"time">>|_], I) -> I;
time_position([_|As], I) -> time_position(As, I+1);
time_position([], _I) -> false.

add_decls_(Sym, Decl, Ds, Decls, Bs) ->
    case maps:find(Sym, Decls) of
	error ->
	    add_decls(Ds, maps:put(Sym, Decl, Decls), Bs);
	{ok,Decl} ->  %% identical redeclaration is harmless
	    add_decls(Ds, Decls, Bs);
	{ok,_} ->
	    {error, {symbol, Sym, already_declared}}
    end.

find_decl(Sym, Decls) ->
    find_decl(Sym, Decls, false).

find_decl(Sym, Decls, _ICase=false) ->
    maps:find(Sym, Decls);
find_decl(Sym, Decls, _ICase=true) ->
    USym = string:uppercase(Sym),
    I = maps:iterator(Decls),
    find_decl_(USym, I).

find_decl_(UName, I) ->
    case maps:next(I) of
	none -> 
	    error;
	{Name,{PType,Arity,Size},I1} ->
	    case string:uppercase(Name) of
		UName ->
		    {ok,{PType,Arity,Size}};
		_ -> 
		    find_decl_(UName, I1)
	    end
    end.

string(Data) ->
    string(Data,false).
string(Binary,ICase) when is_binary(Binary) ->
    string(binary_to_list(Binary),ICase);
string(String,ICase) when is_list(String) ->
    Scan = if ICase -> varp_scani;
	      true -> varp_scan
	   end,
    Scan:init(remove_comments(String)),
    varp_parse:parse_and_scan({Scan, one_token, []}).

tokens(Data) ->
    tokens(Data, false).    
tokens(String,ICase) ->
    Mod = if ICase -> varp_scani;
	     true -> varp_scan
	  end,
    Mod:init(remove_comments(String)),
    case Mod:all_tokens() of
	{ok,Ts,_Ln} -> {ok,Ts};
	Error -> Error
    end.

%% remove C-style comments from data
remove_comments([$/,$/|Cs]) -> remove_comments(remove_line(Cs));
remove_comments([$#|Cs]) -> remove_comments(remove_line(Cs));
remove_comments([$/,$*|Cs]) -> remove_comments(remove_block(Cs));
remove_comments([C|Cs]) -> [C|remove_comments(Cs)];
remove_comments([]) -> [].

%% remove until */ but keep all \n
remove_block([$*,$/|Cs]) -> Cs;
remove_block([$\n|Cs]) -> [$\n|remove_block(Cs)];
remove_block([_|Cs]) -> remove_block(Cs);
remove_block([]) -> [].

%% remove until end-of-line (but keep it)
remove_line(Cs=[$\n|_]) -> Cs;
remove_line([_|Cs]) -> remove_line(Cs);
remove_line([]) -> [].

clear_local_timeout(Bs) ->
    Bs#bs { t_local = undefined }.

set_local_timeout(Bs, Timeout) when is_number(Timeout), Timeout > 0 ->
    TRef = erlang:start_timer(trunc(1000*Timeout), undefined, ok),
    Bs#bs { t_local = TRef };
set_local_timeout(Bs, infinity) ->
    Bs#bs { t_local = undefined }.

clear_global_timeout(Bs) ->
    Bs#bs { t_global = undefined }.

set_global_timeout(Bs, Timeout) when is_number(Timeout), Timeout > 0 ->
    TRef = erlang:start_timer(trunc(1000*Timeout), undefined, ok),
    Bs#bs { t_global = TRef };
set_global_timeout(Bs, infinity) ->
    Bs#bs { t_global = undefined }.

%% FIXME: read_timer + receive may be fast than
%%  calling monotonic_time + couters:get !?

check_timeout_or_cancel(Bs, Counter, CheckInterval) ->
    Time1 = erlang:monotonic_time(millisecond),
    Time0 = counters:get(Bs#bs.counters, Counter),
    if Time0 =:= 0 ->
	    counters:put(Bs#bs.counters,Counter,Time1),
	    false;
       Time1 - Time0 >= CheckInterval ->
	    counters:put(Bs#bs.counters,Counter,Time1),
	    stat_progress(Bs),
	    is_timeout_or_was_canceled(Bs);
       true ->
	    false
    end.

%%--------------------------------------------------------------------
%% --statistics: the search logged as it runs.  The search plugins
%% check for timeout every second (check_timeout_or_cancel), and that
%% is where a line is written, when --statistics-interval seconds have
%% passed since the last one: the rates since the previous line, the
%% bound variables as a share of all, the level and the live clauses.
%% A summary with the rates over the whole search comes at the end.
%% The state lives in the process dictionary, so every clone of a
%% parallel run logs its own lines (varp_parallel tags them).
%%--------------------------------------------------------------------

-record(sc, { t, conflicts, learned, lits, props, decisions,
	      nvars, bound, fixed }).

stat_counters(#bs{ vp = Vp }) ->
    #sc{ t = erlang:monotonic_time(microsecond),
	 conflicts = varp_nif:getstat(Vp, conflict_counter),
	 learned = varp_nif:getstat(Vp, learnt_counter),
	 lits = varp_nif:getstat(Vp, learnt_literal_counter),
	 props = varp_nif:getstat(Vp, number_of_propagations),
	 decisions = varp_nif:getstat(Vp, decision_counter),
	 nvars = get_number_of_variables(Vp),
	 bound = varp_nif:getstat(Vp, number_of_bound_variables),
	 %% fixed for good: bound at level 0 or substituted away
	 fixed = varp_nif:getstat(Vp, number_of_fixed_variables) +
	     varp_nif:getstat(Vp, number_of_subst_variables) }.

stat_on(Bs) ->
    maps:get(statistics, Bs#bs.option, false) =:= true.

stat_start(Bs) ->
    case stat_on(Bs) of
	true ->
	    C = stat_counters(Bs),
	    put(stat_first, C),
	    put(stat_last, C),
	    %% what the build fixed is given, not found: leave it out of
	    %% the percentages
	    put(stat_given, C#sc.fixed),
	    case get(stat_header_done) of
		true -> ok;
		_ -> put(stat_header_done, true), stat_header()
	    end;
	false -> ok
    end.

stat_progress(Bs) ->
    case stat_on(Bs) andalso get(stat_last) of
	Last = #sc{} ->
	    Now = stat_counters(Bs),
	    Interval = maps:get(statistics_interval, Bs#bs.option, 1),
	    %% the plugins call this once a second of their own clock:
	    %% a little slack, or a check just short of the interval
	    %% skips a line and the first one comes at 2 s
	    case (Now#sc.t - Last#sc.t) / 1.0e6 >= 0.95 * Interval of
		true ->
		    put(stat_last, Now),
		    stat_line(Bs, "", Last, Now);
		false -> ok
	    end;
	_ ->
	    %% a clone, or a search outside do_run: start here
	    case stat_on(Bs) of
		true -> stat_start(Bs);
		false -> ok
	    end
    end.

stat_summary(Bs) ->
    case stat_on(Bs) andalso get(stat_first) of
	First = #sc{} ->
	    stat_line(Bs, "total", First, stat_counters(Bs)),
	    erase(stat_first), erase(stat_last), erase(stat_given);
	_ -> ok
    end.

%% A driver that grows the circuit between searches (bmc) brackets the
%% build with these: what the build fixes is given, what the searches
%% fixed so far stays found.
stat_build_begin(Bs) ->
    case stat_on(Bs) andalso get(stat_given) of
	Given when is_integer(Given) ->
	    put(stat_found, (stat_counters(Bs))#sc.fixed - Given);
	_ -> ok
    end.

stat_build_end(Bs) ->
    case stat_on(Bs) andalso get(stat_found) of
	Found when is_integer(Found) ->
	    put(stat_given, (stat_counters(Bs))#sc.fixed - Found),
	    erase(stat_found);
	_ -> ok
    end.

stat_header() ->
    io:format("~s~-11s ~8s ~14s ~14s ~14s ~14s ~5s ~7s ~7s ~5s ~8s\n",
	      [stat_tag(), "stat:", "time", "conflicts (/s)", "learned (/s)",
	       "props (/s)", "decisions (/s)", "len", "bound", "fixed",
	       "level", "clauses"]).

%% len is the mean length of the clauses learned since the previous
%% line; bound and fixed are shares of the variables the build left
%% open (the given ones are taken out of both numerator and denominator)
stat_line(#bs{ vp = Vp }, What, #sc{ t = T0 } = A, #sc{ t = T1 } = B) ->
    Dt = max(1, T1 - T0) / 1.0e6,
    First = get(stat_first),
    Elapsed = (T1 - First#sc.t) / 1.0e6,
    Rate = fun(F) -> stat_rate(element(F, B) - element(F, A), Dt, element(F, B)) end,
    Len = case B#sc.learned - A#sc.learned of
	      0 -> "-";
	      DL -> io_lib:format("~.1f", [(B#sc.lits - A#sc.lits) / DL])
	  end,
    Given = min(get(stat_given), B#sc.fixed),
    Open = max(1, B#sc.nvars - Given),
    Live = varp_nif:getstat(Vp, number_of_clauses) - varp_nif:getstat(Vp, number_of_dead_clauses),
    io:format("~s~-11s ~7.1fs ~14s ~14s ~14s ~14s ~5s ~6.1f% ~6.1f% ~5w ~8s\n",
	      [stat_tag(), "stat:" ++ What, Elapsed,
	       Rate(#sc.conflicts), Rate(#sc.learned), Rate(#sc.props), Rate(#sc.decisions),
	       Len, 100 * max(0, B#sc.bound - Given) / Open,
	       100 * max(0, B#sc.fixed - Given) / Open,
	       varp_nif:level(Vp), stat_human(Live)]).

%% "1234 (567/s)" with the total so far, compact
stat_rate(Delta, Dt, Total) ->
    io_lib:format("~s (~s)", [stat_human(Total), stat_human(round(Delta / Dt))]).

stat_human(N) when N < 10000 -> integer_to_list(N);
stat_human(N) when N < 1000000 -> io_lib:format("~wk", [N div 1000]);
stat_human(N) when N < 10000000 -> io_lib:format("~.1fM", [N / 1000000]);
stat_human(N) -> io_lib:format("~wM", [N div 1000000]).

%% a parallel clone tags its lines with its number
stat_tag() ->
    case get(stat_clone) of
	undefined -> "";
	I -> io_lib:format("[~w] ", [I])
    end.

is_timeout_or_was_canceled(Bs) ->
    Canceled = was_canceled(),
    case is_timeout(Bs) of
	true ->
	    {true,?TIMEOUT};
	false ->
	    if Canceled ->
		    {true,?CANCEL};
	       true ->
		    false
	    end
    end.

was_canceled() ->
    receive
	{cancel,_From} ->
	    true
    after 0 ->
	    false
    end.
	    

is_timeout(Bs) ->
    is_local_timeout(Bs) orelse is_global_timeout(Bs).

is_local_timeout(Bs) ->
    case read_timer(Bs#bs.t_local) of
	0 -> true;
	_T -> 
	    %% io:format("local_time=~w\n", [_T]),
	    false
    end.

is_global_timeout(Bs) ->
    case read_timer(Bs#bs.t_global) of
	0 -> true;
	_T ->
	    %% io:format("global_time=~w\n", [_T]),
	    false
    end.

read_timer(undefined) -> 
    infinity;
read_timer(TRef) when is_reference(TRef) ->
    case erlang:read_timer(TRef) of
	false -> 0;
	Remain -> Remain
    end.

%% This is the negation of the decision variables blocking the
%% current model.
%% The clause that rules the model just found out, for the next one.
%% It is over the atoms (the variables of the formula) with a value,
%% not over the decisions: a decision on an internal variable that
%% the model does not determine (a gate in a branch nobody takes)
%% would otherwise come back toggled as the same model again.  With
%% --phase false on die_hard_system at k=7 that gave 300 models of
%% which 2 were distinct, and a count that never ended.
block_clause(Bs) ->
    Vp = Bs#bs.vp,
    N = get_number_of_variables(Vp),
    case [-L || I <- lists:seq(1, N), varp_nif:isatom(Vp, I),
		L <- [atom_literal(Vp, I)], is_integer(L)] of
	[] -> block_decisions(Bs);
	Clause -> Clause
    end.

%% the literal of atom I that is true in the model, or none
atom_literal(Vp, I) ->
    case varp_nif:value(Vp, I) of
	true -> I;
	false -> -I;
	_ -> undefined
    end.

block_decisions(Bs) ->
    Level = varp_nif:level(Bs#bs.vp),
    block_clause_(Bs, Level, []).

block_clause_(_Bs, 0, Clause) ->
    Clause;
block_clause_(Bs, Level, Clause) ->
    Xi = varp_nif:get_decision(Bs#bs.vp, Level),
    block_clause_(Bs, Level-1, [-Xi|Clause]).

%% the original clauses a refutation used, as text, under --log info
proof_core(_P, #{ refuted := false }, _Bs) -> ok;
proof_core(P, #{ core := Core }, Bs) ->
    case ?LOG_LEVEL_INFO =< maps:get(log, Bs#bs.option, ?LOG_LEVEL_NONE) of
	false -> ok;
	true ->
	    {Clauses, _} = varp_proof:cnf(P),
	    Cnf = maps:from_list(Clauses),
	    [case maps:find(Id, Cnf) of
		 {ok, Ls} ->
		     io:format("core: ~s\n",
			       [lists:join(" ", [proof_literal(Bs, L) || L <- Ls])]);
		 error -> ok
	     end || Id <- Core],
	    ok
    end.

%% --lrat <base>: the proof as <base>.cnf and <base>.lrat, checked
proof_lrat(P, Summary = #{ refuted := true, replayed := true }, Bs) ->
    case maps:get(lrat, Bs#bs.option, "") of
	"" -> ok;
	Base0 ->
	    Dir = maps:get(outdir, Bs#bs.option, ""),
	    Base = if Dir =:= "" -> Base0; true -> filename:join(Dir, Base0) end,
	    case varp_proof:rules(P) of
		[] ->
		    {ok, N, Lines} = varp_lrat:write(P, Base, Summary),
		    Check = varp_lrat:check(Base ++ ".cnf", Base ++ ".lrat"),
		    io:format("% lrat: ~s.cnf ~w clauses, ~s.lrat ~w lines, check ~p\n",
			      [Base, N, Base, Lines, Check]);
		_ ->
		    io:format("% lrat: the formula has rules, which LRAT cannot "
			      "state; --veripb can\n")
	    end
    end;
proof_lrat(_P, _Summary, Bs) ->
    case maps:get(lrat, Bs#bs.option, "") of
	"" -> ok;
	_ -> io:format("% lrat: no refutation to write\n")
    end.

%% --veripb <base>: the proof as <base>.opb and <base>.pbp
proof_veripb(P, #{ refuted := true, replayed := true }, Bs) ->
    case maps:get(veripb, Bs#bs.option, "") of
	"" -> ok;
	Base0 ->
	    Dir = maps:get(outdir, Bs#bs.option, ""),
	    Base = if Dir =:= "" -> Base0; true -> filename:join(Dir, Base0) end,
	    {ok, N, Steps} = varp_veripb:write(P, Base),
	    io:format("% veripb: ~s.opb ~w constraints, ~s.pbp ~w steps\n",
		      [Base, N, Base, Steps])
    end;
proof_veripb(_P, _Summary, Bs) ->
    case maps:get(veripb, Bs#bs.option, "") of
	"" -> ok;
	_ -> io:format("% veripb: no refutation to write\n")
    end.

proof_literal(Bs, L) ->
    case varp_nif:get_symbol(Bs#bs.vp, abs(L)) of
	[{P,bool,1,0}] when L < 0 -> [$!|varp_format:format_internal_symbol(P)];
	[{P,bool,1,0}] -> varp_format:format_internal_symbol(P);
	_ -> integer_to_list(L)
    end.

%% Decision clause, use for proof output
decision_clause(Bs) ->
    Level = varp_nif:level(Bs#bs.vp),
    decision_clause(Bs, Level).

decision_clause(_Bs, 0) ->
    [];
decision_clause(Bs, Level) ->
    case varp_nif:get_undo_state(Bs#bs.vp, Level) of
	done -> decision_clause(Bs,Level-1);
	undefined -> error(bad_level);
	_ -> %% set or toggle
	    Xi = varp_nif:get_decision(Bs#bs.vp, Level),
	    [-Xi|decision_clause__(Bs,Level-1)]
    end.

decision_clause__(_Bs, 0) ->
    [];
decision_clause__(Bs, Level) ->
    Xi = varp_nif:get_decision(Bs#bs.vp, Level),
    [-Xi|decision_clause__(Bs, Level-1)].

%% nif calls and lowlevel utils
variable_info(Vp, Index) ->
    [{What,varp_nif:variable_info(Vp, Index, What)} || 
	What <-variable_info_keys()].

variable_info_keys() ->
    [implication, implication_clause,
     level, phase, degree, is_atom, is_used, symbol].

literal_info(Vp,Index) ->
    [{What,varp_nif:literal_info(Vp,Index,What)} ||
	What <- literal_info_keys()].

literal_info_keys() ->
    [mark, inqueue, degree, user, xref, symbol].

%% Get all clauses in queue
get_queue(Vp) ->
    case varp_nif:queue_first(Vp) of
	false -> [];
	I ->
	    get_queue_(Vp,I,[I])
    end.

get_queue_(Vp,I,Acc) ->
    case varp_nif:queue_next(Vp,I) of
	false -> lists:reverse(Acc);
	J -> get_queue_(Vp,J,[J|Acc])
    end.

-spec new() -> varp_nif:varp().
	  
new() ->
    varp_nif:new(#{}).

version() ->
    varp_nif:getopt(new(), version).

i() ->
    Vt = new(),
    _ = [ io:format("~w: ~p\n", [Key,varp_nif:getstat(Vt, Key)]) || 
	    Key <- 
		[version,
		 literal_size,
		 literal_integer,
		 value_packing,
		 memory_literal_size,
		 memory_variable_size,
		 memory_clause_size,
		 memory_symbol_size,
		 memory_size
		]],
    _ = [ io:format("~w: ~p\n", [Key,varp_nif:getopt(Vt, Key)]) || 
	    Key <- 
		[xref,
		 hash,
		 init_phase,
		 use_phase,
		 seed
		]],
    ok.

i(Vp) ->
    _ = [ io:format("~w: ~p\n", [Key,varp_nif:getstat(Vp, Key)]) ||
	    Key <- stat_keys()],
    ok.

getstat(Vp) ->
    [ {Key,varp_nif:getstat(Vp, Key)} || Key <- stat_keys()].

stat_keys() ->
    [
     number_of_clauses,
     number_of_dead_clauses,
     number_of_conflicting_clauses,
     number_of_variables,
     number_of_bound_variables,
     number_of_unbound_variables,
     bcp_counter,
     conflict_counter,
     clause_n_counter,
     clause_2_counter,
     clause_3_counter,
     clause_d_counter,
     size,
     level,
     version,
     literal_size,     %% 8,16,32,64 (sizeof literal)
     literal_integer,  %% true,false (integer or pointer)
     value_packing,    %% 1,4,undefined (variable value packing)
     memory_literal_size,
     memory_variable_size,
     memory_clause_size,
     memory_symbol_size,
     memory_size
    ].


getopts(Vp) ->
    [ {Key,varp_nif:getopt(Vp, Key)} || Key <- option_keys()].
    
option_keys() ->
    [
     qtype,
     xref,             %% xref is used (need for saturate with substitution)
     vsids,
     decay,            %% VSIDS activity decay, 0 = order list
     hash,             %% hash is used
     init_phase,       %% initial phase value
     use_phase,        %% used saved phase value
     all_used,
     max_conflicting,
     seed,
     %% globally "known" options
     carry,
     borrow,
     overflow,
     divz,
     icase,
     undeclared
    ].

memory() ->
    memory(new()).

memory(Vp) ->
    Keys = [number_of_variables,
	    number_of_clauses,
	    memory_literal_size,
	    memory_variable_size,
	    memory_clause_size,
	    memory_symbol_size,
	    memory_size],
    [ {Key,varp_nif:getstat(Vp, Key)} || Key <- Keys].
    

get_number_of_variables(Vp) ->
    varp_nif:getstat(Vp, number_of_variables).

get_number_of_bound_variables(Vp) ->
    varp_nif:getstat(Vp, number_of_bound_variables).

get_number_of_unbound_variables(Vp) ->
    varp_nif:getstat(Vp, number_of_unbound_variables).

get_number_of_clauses(Vp) ->
    varp_nif:getstat(Vp, number_of_clauses).

get_number_of_dead_clauses(Vp) ->
    varp_nif:getstat(Vp, number_of_dead_clauses).

get_number_of_conflicting_clauses(Vp) ->
    varp_nif:getstat(Vp, number_of_conflicting_clauses).

get_max_clause_length(Vp) ->
    varp_nif:getstat(Vp, max_clause_length).

get_clause_bcp_counter(Vp) ->
    varp_nif:getstat(Vp, clause_bcp_counter).

get_clause_bcp_counter(Vp,n) ->
    varp_nif:getstat(Vp, clause_n_counter);
get_clause_bcp_counter(Vp,2) ->
    varp_nif:getstat(Vp, clause_2_counter);
get_clause_bcp_counter(Vp,3) ->
    varp_nif:getstat(Vp, clause_3_counter);
get_clause_bcp_counter(Vp,dead) ->
    varp_nif:getstat(Vp, clause_d_counter).

get_bcp_counter(Vp) ->
    varp_nif:getstat(Vp, bcp_counter).

get_conflict_counter(Vp) ->
    varp_nif:getstat(Vp, conflict_counter).

%% get the very latest binding
-spec get_latest_binding(Vp::varp_nif:varp()) ->
	  {Var::integer(),Value::integer()}|false.

get_latest_binding(Vp) ->
    case varp_nif:get_nbindings(Vp,1,false) of
	[B={Var,_Val}|_] when is_integer(Var) -> B;
	_ -> false
    end.

get_all_bindings(V) ->
    Level = varp_nif:level(V),
    [{L,varp_nif:get_decision(V,L),varp_nif:get_bindings(V, L)} ||
	L <- lists:seq(Level,0,-1)].

get_bindings_list(Vp, Level) ->
    varp_nif:get_bindings(Vp, Level, false, false).
get_bindings_list(Vp, Level, Trail) ->
    varp_nif:get_bindings(Vp, Level, Trail, false).

get_bindings_trail(Vp, Level) ->
    varp_nif:get_bindings(Vp, Level, true, false).

%% bcp over vector [X1,X2,...]
%% example X1,X2,X3
%% -X1 -X2 -X3  = E0
%% -X1 -X2  X3  = E1
%% -X1  X2 -X3  = E2
%% -X1  X2  X3  = E3
%%  X1 -X2 -X3  = E4
%%  X1 -X2  X3  = E5
%%  X1  X2 -X3  = E6
%%  X1  X2  X3  = E7
%% 
%%  Y10 = intersect(E0,E1,E2,E3)
%%  Y11 = intersect(E4,E5,E6,E7)
%%
%%  Y20 = intersect(E2,E3,E6,E7)
%%  Y21 = intersect(E0,E1,E4,E5)
%% 
%%  Y30 = intersect(E1,E3,E5,E7)
%%  Y31 = intersect(E0,E2,E4,E6)
%%
%%  intersect_var(X1, Y10, Y11)
%%  intersect_var(X2, Y20, Y21)
%%  intersect_var(X3, Y30, Y31)
%%
vec_sat_lap(V,K,Q,F,R) ->
    case vec_create(V, K) of
	[] -> true;
	Vec0 -> vec_sat_lap_(V,Vec0,Q,F,R)
    end.

%% FIXME? if a vector
%% contain a constant, we should probably update the
%% vector to speed up things (a bit)?
vec_sat_lap_(V,Vec0,Q,F,R) ->
    vec_sat_lap_(V,Vec0,Q,F,R,undefined).

vec_sat_lap_(V,Vec0,Q,F,R,FriendMap) ->
    case vec_sat(V,Vec0,Q,F,R,true,FriendMap) of
	false -> false;
	true ->
	    case vec_step(V, Vec0) of
		false -> true;
		Vec1 -> 
		    vec_sat_lap_(V,Vec1,Q,F,R,FriendMap)
	    end
    end.

vec_sat(V,V0,Q,F,R) ->
    vec_sat(V,V0,Q,F,R,true,undefined).

vec_sat(V,V0,Q,F,R,FriendMap) ->
    vec_sat(V,V0,Q,F,R,true,FriendMap).

vec_sat(V,V0,Q,F,R,Subst,FriendMap) ->
    vec_sat(V,V0,Q,F,R,Subst,FriendMap,undefined).

%% OnModel: a fun called when one assignment of the vector binds every
%% variable without a conflict, which is a model. It is called while
%% the bindings are in place (to print or collect the model) and its
%% result is returned as {model, Result}.
vec_sat(V,V0,Q,F,R,Subst,FriendMap,OnModel) ->
    V1 = vec_extend(V, V0, Q),
    V2 = vec_extend_friend(V, V1, F, FriendMap),
    V3 = vec_extend_rand(V, V2, R),
    ?dbg0("V0=~w, V1=~w, V2=~w, V3=~w\n", [V0,V1,V2,V3]),
    vec_sat(V, V3, Subst, OnModel).

vec_sat(Vp, Vi) ->
    vec_sat(Vp, Vi, true).

vec_sat(V, Vec, Subst) ->
    vec_sat(V, Vec, Subst, undefined).

vec_sat(V, Vec, Subst, OnModel) when is_list(Vec) ->
    0 = varp_nif:push(V),
    Res = try satv_(V,list_to_tuple(Vec),OnModel)
	  catch throw:{'$vec_model', M} -> {model, M}
	  end,
    varp_nif:pop(V, 0),
    ?dbg0("Vec ~w, Res=~w\n", [Vec, Res]),
    case Res of
	false ->
	    false;
	{model, _} ->
	    Res;
	[] ->
	    true;
	Bs ->
	    case install_bindings0(V, Subst, Bs) of
		true ->
		    varp_nif:bcp(V);
		false ->
		    false
	    end
    end.

satv_(V, Vt, OnModel) when is_tuple(Vt) ->
    N = tuple_size(Vt),
    case bcpv_(V,(1 bsl N)-1, Vt, [], OnModel) of
	false -> false;   %% a learned unit contradicts the base level
	Bt -> satvar_(V, 0, N, Vt, Bt, [])
    end.

%% eval for variable I 
satvar_(V, I, N, Vt, Bt, Bs) when I < N ->
    Vi = element(I+1, Vt),
    ?dbg0("~w: Vi = ~w (Vt=~w)\n", [I,Vi,Vt]),
    Js = lists:seq(0, (1 bsl N)-1),
    B1s = [element(J+1,Bt) || J <- Js, (J band (1 bsl I)) =/= 0],
    B1 = interv(V,B1s),
    ?dbg0("~w/1: ~w => ~w\n", [Vi,B1s,B1]),
    B0s = [element(J+1,Bt) || J <- Js, (J band (1 bsl I)) =:= 0],
    B0 = interv(V,B0s),
    ?dbg0("~w/0: ~w =>  ~w\n", [Vi,B0s,B0]),
    if B0 =:= false, B1 =:= false ->
	    ?dbg0("  B2 = ~w\n", [false]),
	    false;
       B0 =:= false, B1 =:= {} -> 
	    ?dbg0("  B2 = ~w\n", [{}]),
	    satvar_(V, I+1, N, Vt, Bt, Bs);
       B1 =:= false, B0 =:= {} -> 
	    ?dbg0("  B2 = ~w\n", [{}]),
	    satvar_(V, I+1, N, Vt, Bt, Bs);
       B0 =:= false ->
	    ?dbg0("  B2 = ~w\n", [B1]),
	    satvar_(V, I+1, N, Vt, Bt, [B1|Bs]);
       B1 =:= false ->
	    ?dbg0("  B2 = ~w\n", [B0]),
	    satvar_(V, I+1, N, Vt, Bt, [B0|Bs]);
       true ->
	    case intersect_bindings(V, Vi, B0, B1) of
		{} ->
		    ?dbg0("  B2 = ~w\n", [{}]),
		    satvar_(V, I+1, N, Vt, Bt, Bs);
		B2 ->
		    ?dbg0("  B2 = ~w\n", [B2]),
		    satvar_(V, I+1, N, Vt, Bt, [B2|Bs])
	    end
    end;
satvar_(_V, N, N, _Vt, _Bt, Bs) ->
    Bs.

%% interv0(_V, As) ->
%%    intersect(As).

interv(_V, []) -> false;
interv(V, [false|As]) -> interv(V, As);
interv(V, [A|As]) -> varp_nif:mark(V, A), interv_(V, As).

interv_(V, [false|As]) -> interv_(V, As);
interv_(V, [A|As]) -> varp_nif:intersect_marks(V, A), interv_(V, As);
interv_(V, []) -> varp_nif:get_marked(V, true).


bcpv_(_V,-1, _Vt, Acc, _OnModel) ->
    list_to_tuple(Acc);
bcpv_(V,I, Vt, Acc, OnModel) ->
    Vec = vtl(V, I, Vt),
    ?dbg0("bcpv: ~w\n", [Vec]),
    L = varp_nif:push(V),
    case varp_nif:vbcp(V, Vec) of
	true ->
	    model_found(V, OnModel),
	    Ei = bcpv_bindings(V, L+1),
	    varp_nif:pop(V, L),
	    bcpv_(V,I-1, Vt, [Ei|Acc], OnModel);
	{_J,_Lj} -> %% Vec[J]=Lj is inconsistent
	    %% io:format("~w: level=~w\n", [L, varp_nif:level(V)]),
	    varp_nif:pop(V, L),
	    bcpv_(V, I-1, Vt, [false|Acc], OnModel);
	    %% case varp_nif:implication_clause(V, -Lj) of
	    %% -1 ->  %% Probably a unit
	    %% varp_nif:pop(V, L),
	    %% bcpv_(V, I-1, Vt, [false|Acc]);
	    %% CCix ->
	    %% 		    bcpv_vconflict(V,L,CCix,Lj,I-1,Vt,[false|Acc])
	    %% end;
	false ->  %% Last eval is contradictory
	    %% varp_nif:pop(V, L),
	    %% bcpv_(V, I-1, Vt, [false|Acc])
	    %% FIX: optional learn option!
	    bcpv_conflict(V,L,I-1, Vt, [false|Acc], OnModel)
    end.

%% every variable bound and no conflict: a model (a lucky shot)
model_found(_V, undefined) ->
    ok;
model_found(V, OnModel) ->
    NV = get_number_of_variables(V),
    NB = get_number_of_bound_variables(V),
    if NV =:= NB -> throw({'$vec_model', OnModel()});
       true -> ok
    end.

%% a conflict while evaluating one assignment of the vector: learn from
%% it. A learned unit goes to the base level; when it conflicts there
%% the formula is inconsistent (the base level holds no decisions) and
%% false is returned instead of the binding tuple.
bcpv_conflict(Vp, L, I, Vt, Acc, OnModel) ->
    case varp_conflict:analyze(Vp, 0, local) of
	[{1,_Count,Aix}|_] ->
	    ?dbg0("UNIT=~w\n", [varp_nif:get_clause(Vp, Aix)]),
	    varp_nif:pop(Vp, L),
	    true = varp_nif:move_clause(Vp, Aix, gamma),
	    case varp_nif:bcp(Vp) of
		true ->
		    bcpv_(Vp,I, Vt, Acc, OnModel);
		false ->
		    false
	    end;
	[{_Len,_Count,Aix}|_] ->
	    ?dbg0("LEARN=~w\n", [varp_nif:get_clause(Vp, Aix)]),
	    varp_nif:pop(Vp, L),
	    {true,_Gix} = varp_nif:move_clause(Vp, Aix, gamma),
	    bcpv_(Vp, I, Vt, Acc, OnModel);
	[] ->
	    varp_nif:pop(Vp, L),
	    bcpv_(Vp,I,Vt,Acc, OnModel)
    end.

-ifdef(unused).
bcpv_vconflict(V,L,CCix,Lj,I,Vt,Acc) ->
    ?dbg0("CCix=~w, Lj=~w\n", [CCix, Lj]),
    ?dbg0("~w=>~s\n", [-Lj,format_clause(V,CCix)]),
    %% Bump?
    case varp_nif:conflict(V, 0, CCix, -Lj) of
	undefined ->  %% duplicate
	    varp_nif:pop(V, L),
	    bcpv_(V, I, Vt, Acc);
	Aix when is_integer(Aix) ->
	    Len0 = varp_nif:clause_info(V, Aix, length),
	    io:format("CLAUSE[~w]=~w\n", [Len0,varp_nif:get_clause(V, Aix)]),
	    case varp_nif:minimize(V, Aix, local) of
		undefined -> %% duplicate
		    ?dbg0("DUPLICATE\n", []),
		    bcpv_(V, I, Vt, Acc);
		1 ->
		    ?dbg0("UNIT ~w\n", [varp_nif:get_clause(V, Aix)]),
		    varp_nif:pop(V, L),
		    true = varp_nif:move_clause(V, Aix, gamma),
		    true = varp_nif:bcp(V),
		    bcpv_(V,I, Vt, Acc);
		Len ->
		    ?dbg0("Removed: ~w\n,", [Len0-Len]),
		    %% io:format("LEARN=~w\n", [varp_nif:get_clause(V, Aix)]),
		    varp_nif:pop(V, L),
		    {true,_Gix} = varp_nif:move_clause(V,Aix,gamma),
		    bcpv_(V, I, Vt, Acc)
	    end
    end.
-endif.

%% Get bindings on all levels, assume a decision
%% is present on (almost) all levels.
bcpv_bindings(V, L) ->
    bcpv_bindings_(V, L, varp_nif:level(V), []).

bcpv_bindings_(V, L, Lmax, Acc) when L =< Lmax ->
    %% ????
    case varp_nif:get_bindings(V, L, false, _AsTuple=false) of
	[] ->
	    bcpv_bindings_(V, L+1, Lmax, Acc);
	[_Decide|Bs] ->
	    %% io:format("Bs = ~w\n", [Bs]),
	    bcpv_bindings_(V, L+1, Lmax, [Bs|Acc])
    end;
bcpv_bindings_(_V, _L, _Lmax, Acc) ->
    lists:append(lists:reverse(Acc)).

-ifdef(unused).
%% format clause as [~w/0, ~w/1 ~w]
format_clause(V, Cix) when is_integer(Cix) ->
    format_clause(V, get_clause(V, Cix, undefined,true));
format_clause(V, [A|As]) ->
    ["[", format_lit(V,A), format_clause1(V, As), "]"].

format_clause1(V, As) ->
    [[",", format_lit(V, Ai)] || Ai <- As].

format_lit(V, A) ->
    case varp_nif:value(V, A) of
	false -> io_lib:format("~w/0", [A]);
	true -> io_lib:format("~w/1", [A]);
	undefined -> io_lib:format("~w", [A])
    end.
-endif.

%% eval all 2^N combinations of Vt
%% bcpv_(_V,-1, _Vt, Acc) ->
%%     list_to_tuple(Acc);
%% bcpv_(V,I, Vt, Acc) ->
%%     varp_nif:push(V),
%%     case bindv(V, I, Vt) of
%% 	false ->
%% 	    varp_nif:queue_clear(V),
%% 	    varp_nif:pop(V),
%% 	    bcpv_(V,I-1, Vt, [false|Acc]);
%% 	true ->
%% 	    L = varp_nif:push(V),
%% 	    Ei = case varp_nif:bcp(V) of
%% 		     false -> false;
%% 		     true -> varp_nif:get_bindings(V, L+1)
%% 		 end,
%% 	    varp_nif:pop(V),
%% 	    varp_nif:pop(V),
%% 	    bcpv_(V,I-1, Vt, [Ei|Acc])
%%     end.

%% extract the I:th permutaion from Vt
%%  vtl(0, {A,B,C}) -> [A,B,C]
%%  vtl(2#111, {A,B,C}) -> [A,B,C]
%%  vtl(2#011, {A,B,C}) -> [-A,B,C]

%% to be used with new vbcp(Vp, Xs, true)
vtl(V, I, Vt) ->
    vtl_(V, tuple_size(Vt), I, Vt, []).
vtl_(_V, 0, _I, _Vt, Acc) ->
    Acc;
vtl_(V, J, I, Vt, Acc) ->
    E = element(J,Vt),
    if I band (1 bsl (J-1)) =/= 0 ->
	    vtl_(V, J-1, I, Vt, [E|Acc]);
       true -> 
	    vtl_(V, J-1, I, Vt, [-E|Acc])
    end.

-ifdef(unused).
%% given number I set vars in Vt according to bit
bindv(V, I, Vt) ->
    bindv(V, tuple_size(Vt), I, Vt).
    
bindv(_V, 0, _I, _Vt) ->
    true;
bindv(V, J, I, Vt) ->
    Xj = if I band (1 bsl (J-1)) =/= 0 -> 
		 element(J,Vt); 
	    true ->
		 -element(J,Vt)
	 end,
    varp_nif:bind(V,Xj) andalso bindv(V,J-1,I,Vt).
-endif.

intersect_var(Vp, Var, Bs0) ->
    varp_nif:intersect_var(Vp, Var, Bs0, ?BINDING_AS_TUPLE).

intersect_bindings(Vp, Var, Bs0, Bs1) ->
    varp_nif:mark(Vp, Bs1),
    varp_nif:intersect_var(Vp, Var, Bs0, true).

get_marked(Vp) ->
    varp_nif:get_marked(Vp, ?BINDING_AS_TUPLE).

intersect_var0(_Vp, Var, Bs0, Bs1) ->
    intersect_var0_(Var, Bs0, bindings_to_map(Bs1)).

intersect_var0_(Var, [X|Bs0], Map) ->
    case maps:find(X, Map) of
	{ok,true} ->
	    %% !Var => X,  Var => X  
	    [X | intersect_var0_(Var, Bs0, Map)];
	error ->
	    case maps:find(-X, Map) of
		{ok,true} ->
		    %% !Var => X  Var => !X
		    [{Var,-X} | intersect_var0_(Var, Bs0, Map)];
		error ->
		    intersect_var0_(Var, Bs0, Map)
	    end
    end;
intersect_var0_(_Var, [], _Map) ->
    [].

%% intersect a list of list of bindings - return bindings
intersect([]) -> false;
intersect([A]) -> A;
intersect([A,B]) -> intersect_(A,B);
intersect([false|Bs]) -> intersect(Bs);
intersect([A|Bs]) -> intersect__(Bs, bindings_to_map(A)).

intersect__([false|Bs], Map) -> intersect__(Bs, Map);
intersect__([B|Bs], Map) -> intersect__(Bs, inter_map(B, Map));
intersect__([], Map) -> map_to_bindings(Map).

%% intersect two binding lists
intersect(As, Bs) -> intersect_(As, Bs).

intersect_(false, Bs) -> Bs;
intersect_(As, false) -> As;
intersect_(As, Bs) -> inter_values(Bs, bindings_to_map(As)).

inter_map(Bs, Map) ->
    inter_map_(Bs, Map, #{}).

inter_map_([B|Bs], Map, Dst) ->
    case maps:find(B, Map) of
	{ok,true} -> inter_map_(Bs, Map, Dst#{ B => true });
	_ -> inter_map_(Bs, Map, Dst)
    end;
inter_map_([], _Map, Dst) ->
    Dst.

inter_values([B|Bs], Map) ->
    case maps:find(B, Map) of
	{ok,true} -> [B | inter_values(Bs, Map)];
	_ -> inter_values(Bs, Map)
    end;
inter_values([], _Map) ->
    [].

%% make map of bindings into list of bindings
map_to_bindings(Map) ->
    [ X || {X,true} <- maps:to_list(Map)].

%% make a set of bindings
bindings_to_map(As) ->
    bindings_to_map(As, #{}).
bindings_to_map([A|As], Map) ->
    bindings_to_map(As, Map#{ A => true });
bindings_to_map([],Map) ->
    Map.

-ifdef(unused).
install_bindings0(V,Bs) ->
    install_bindings0(V,_Subst=true,Bs).
-endif.

install_bindings0(V,Subst,[Bt|Bs]) when is_tuple(Bt) ->
    case install_tuple_bindings_(V, 0, Subst, 1, Bt) of
	true -> install_bindings0(V,Subst,Bs);
	false -> false
    end;
install_bindings0(V,Subst,[B|Bs]) when is_list(B) ->
    case install_list_bindings_(V, 0, Subst, B) of
	true -> install_bindings0(V,Subst,Bs);
	false -> false
    end;
install_bindings0(_V,_Subst,[]) ->
    true.


install_bindings(V,Bs) when is_list(Bs) ->
    install_list_bindings_(V, varp_nif:level(V), true, Bs);
install_bindings(V,Bt) when is_tuple(Bt) ->
    install_tuple_bindings_(V, varp_nif:level(V), true, 1, Bt).

install_bindings(V,Level,Bs) when is_list(Bs) ->
    install_list_bindings_(V, Level, true, Bs);
install_bindings(V,Level,Bt) when is_tuple(Bt) ->
    install_tuple_bindings_(V, Level, true, 1, Bt).

install_tuple_bindings_(_Vp, _Level, _Subst, I, Bt) when I > tuple_size(Bt) ->
    true;
install_tuple_bindings_(Vp, Level, Subst, I, Bt) when I =< tuple_size(Bt) ->
    install_binding(Vp, element(I,Bt), Level, Subst),
    install_tuple_bindings_(Vp,Level,Subst,I+1,Bt).

install_list_bindings_(_Vp,_Level,_Subst,[]) ->
    true;
install_list_bindings_(Vp,Level,Subst,[B|Bs]) ->
    install_binding(Vp, B, Level, Subst),
    install_list_bindings_(Vp,Level,Subst,Bs).


install_binding(Vp, X, _Level, _Subst) when is_integer(X) ->
    ?dbg0("install ~w = 1\n", [X]),
    true = varp_nif:bind(Vp, X);
install_binding(_Vp, {X,X}, _Level, _Subst) ->
    true;
install_binding(Vp, {X,t},  _Level, _Subst) ->
    ?dbg0("install ~w = t\n", [X]),
    true = varp_nif:bind(Vp, X);
install_binding(Vp, {X,f},  _Level, _Subst) ->
    ?dbg0("install ~w = f\n", [X]),
    true = varp_nif:bind(Vp, -X);
install_binding(Vp, {X,Y}, _Level = 0, _Subst = true) ->
    ?dbg0("install ~w = ~w\n", [X, Y]),
    Xa = varp_nif:variable_info(Vp, X, is_atom),
    Ya = varp_nif:variable_info(Vp, Y, is_atom),
    if Ya, not Xa ->
	    varp_nif:subst(Vp, Y, X);
       true ->
	    varp_nif:subst(Vp, X, Y)
    end;
install_binding(_Vp, _Bnd, _Level, _Subst) ->
    false.

%% Import facts found in another instance of the same formula (a clone
%% in the parallel driver) at level 0: a literal is bound, and a
%% substitution {X,Y} (Y stands for X, as the nif reports it) is made
%% with subst when the cross reference is on, else kept as the two
%% binary clauses of the equivalence. Both sides are resolved first,
%% since this instance may have bound or substituted them already.
%% false when a fact contradicts the instance: the formula has no models.
import_facts(_Vp, []) ->
    true;
import_facts(Vp, [Fact|Facts]) ->
    case import_fact(Vp, Fact) of
	true -> import_facts(Vp, Facts);
	false -> false
    end.

import_fact(Vp, X) when is_integer(X) ->
    case resolve(Vp, X) of
	true -> true;
	false -> false;
	L -> varp_nif:bind(Vp, L) andalso varp_nif:bcp(Vp)
    end;
import_fact(Vp, {X, Y}) ->
    case {resolve(Vp, X), resolve(Vp, Y)} of
	{V, V} -> true;
	{Xv, Yv} when is_boolean(Xv), is_boolean(Yv) -> false;
	{Xv, Yl} when is_boolean(Xv) -> import_fact(Vp, signed(Yl, Xv));
	{Xl, Yv} when is_boolean(Yv) -> import_fact(Vp, signed(Xl, Yv));
	{Xl, Yl} when Xl =:= -Yl -> false;
	{Xl, Yl} ->
	    case varp_nif:getopt(Vp, xref) of
		true ->
		    varp_nif:subst(Vp, Xl, Yl) andalso varp_nif:bcp(Vp);
		false ->
		    add_equivalence(Vp, Xl, Yl)
	    end
    end.

%% Import clauses learned in another instance of the same formula into
%% the learned set (gamma) at level 0. A clause is first read against
%% what this instance knows: one with a true literal is dropped, false
%% literals are left out, one that is left empty contradicts the
%% instance (false), and one that is here already is not added again.
%% The units that come out of it are propagated at the end.
import_clauses(Vp, Clauses) ->
    import_clauses_(Vp, Clauses) andalso varp_nif:bcp(Vp).

import_clauses_(_Vp, []) ->
    true;
import_clauses_(Vp, [Lits|Clauses]) ->
    case import_clause(Vp, Lits, []) of
	true -> import_clauses_(Vp, Clauses);
	false -> false
    end.

import_clause(Vp, [L|Ls], Acc) ->
    case varp_nif:value(Vp, L) of
	true -> true;
	false -> import_clause(Vp, Ls, Acc);
	undefined -> import_clause(Vp, Ls, [L|Acc])
    end;
import_clause(_Vp, [], []) ->
    false;
import_clause(Vp, [], Acc) ->
    Lits = lists:reverse(Acc),
    case varp_nif:find_clause(Vp, Lits) of
	false -> varp_nif:add_clause(Vp, Lits, ?GAMMA) =/= false;
	_Cix -> true
    end.

%% a literal as it stands now: its value, or the free literal that
%% represents it (itself when it is not substituted)
resolve(Vp, L) ->
    case varp_nif:bound(Vp, L) of
	undefined -> L;
	V when is_boolean(V) -> V;
	R when is_integer(R) -> resolve(Vp, R)
    end.

signed(L, true) -> L;
signed(L, false) -> -L.

%% X = Y as two clauses in the formula set
add_equivalence(Vp, X, Y) ->
    clause_added(varp_nif:add_clause(Vp, [-X, Y], ?DELTA)) andalso
	clause_added(varp_nif:add_clause(Vp, [X, -Y], ?DELTA)) andalso
	varp_nif:bcp(Vp).

clause_added(false) -> false;
clause_added(error) -> false;
clause_added(_Cix) -> true.

%%
vec_value(V, Vec) ->
    [case varp_nif:value(V, Xi) of
	 undefined -> u;
	 Vi -> Vi
     end || Xi <- Vec].

vec_bind(_V, []) ->
    true;
vec_bind(V, [Xi|Vec]) ->
    varp_nif:bind(V, Xi) andalso vec_bind(V, Vec).

%% read "vector" of unbound variables
vec_create(V, K) ->
    vec_create(V, varp_nif:next_unbound(V), K).

vec_create(_V, false, _K) ->
    [];
vec_create(V, Vi, K) ->
    vec_create_(V, Vi, K-1, [Vi]).

vec_create_(_V, _Vi, 0, Vec) -> 
    Vec;
vec_create_(V, Vi, I, Vec) ->
    case varp_nif:next_unbound(V, Vi) of
	false ->
	    case varp_nif:next_unbound(V) of
		false -> Vec;
		Vj -> vec_create_(V, Vj, I-1, [Vj|Vec])
	    end;
	Vj ->
	    vec_create_(V, Vj, I-1, [Vj|Vec])
    end.

%% add (at most) Q "next" elements to Vec (not already in Vec)
vec_extend(V, Vec, Q) ->
    vec_extend_(V, Vec, Q).

vec_extend_(_V, Vec, 0) -> Vec;
vec_extend_(V, Vec, I) -> 
    case next_unbound_skip(V, hd(Vec), Vec) of
	false -> Vec;
	V1 -> vec_extend_(V, [V1|Vec], I-1)
    end.

vec_extend_friend(V, Vec, P, undefined) ->
    vec_extend(V, Vec, P);
vec_extend_friend(_V, Vec=[Xi|_], P, FriendMap) ->
    %% pick friends from -Xi
    W = maps:get(-Xi, FriendMap, []) -- Vec,
    Vec ++ lists:sublist(W, P).

%%
%% do a saturation run and build a reverse map
%% X -> Y1 Y2 Y3 ...  then 
%% friend(Y1, X)
%% friend(Y2, X)
%% friend(Y3, X)
%%
make_friend_map(V) ->
    make_friend_map_(V, varp_nif:next_unbound(V), #{}).

make_friend_map_(_V, false, Map) -> 
    Map;
make_friend_map_(V, Xi, Map0) ->
    Map1 = add_lit_friends(V, Xi, Map0),
    Map2 = add_lit_friends(V, -Xi, Map1),
    make_friend_map_(V, varp_nif:next_unbound(V, Xi), Map2).

add_lit_friends(V, Xi, Map) ->
    L = varp_nif:push(V),
    case varp_nif:bind(V, Xi) of
	false ->
	    varp_nif:queue_clear(V),
	    varp_nif:pop(V, L),
	    Map;
	true ->
	    varp_nif:push(V),
	    case varp_nif:bcp(V) of
		false ->
		    varp_nif:pop(V, L),
		    Map;
		true ->
		    Map1 = add_friends(get_bindings_list(V, 2), Xi, Map),
		    varp_nif:pop(V, L),
		    Map1
	    end
    end.

add_friends([Yi|Ys], X, Map) ->
    Fs = maps:get(Yi, Map, []),
    case lists:member(X, Fs) of
	true ->
	    add_friends(Ys, X, Map);
	false ->
	    add_friends(Ys, X, maps:put(Yi, [X|Fs], Map))
    end;
add_friends([], _X, Map) ->
    Map.

%% FIXME: add depth info for all friends?
%% depth(V, Yi, DepthMap) ->
%%    Cix = varp_nif:implication_clause(V, Yi),
%%    Clause = varp_nif:get_clause(V, Cix, Yi),
%%    Depth = lists:max([maps:get(-Li, DepthMap) || Li <- Clause])+1,
%%    {Depth, DepthMap#{ Yi => Depth }}.
    
%% add (at most) R random elements to Vec (not already in Vec)
vec_extend_rand(V, Vec, R) ->
    N = get_number_of_variables(V),
    M = get_number_of_unbound_variables(V) - length(Vec),
    vec_extend_rand_(V, Vec, N, M, R).

vec_extend_rand_(_V, Vec, _N, _M, 0) -> Vec;
vec_extend_rand_(_V, Vec, _N, M, _I) when M =< 0 -> Vec;
vec_extend_rand_(V, Vec, N, M, I) ->
    V1 = next_rand_unbound_skip(V, N, Vec),
    vec_extend_rand_(V, [V1|Vec], N, M-1, I-1).

vec_is_bound(_V, []) ->
    false;
vec_is_bound(V, [Xi|Vec]) ->
    case varp_nif:is_bound(V, Xi) of
	true -> true;
	false -> vec_is_bound(V, Vec)
    end.

%% step vector (list) over variables
vec_step(V, Vec) ->
    vec_step(V, Vec, []).

vec_step(_V, [], _Skip) ->
    false;
vec_step(V, [Vi|Vec], Skip) ->
    case next_unbound_skip(V, Vi, Skip) of
	false ->
	    case vec_step(V, Vec, [Vi|Skip]) of
		false -> false;
		Vec1 = [Vj|_] ->
		    case next_unbound_skip(V, Vj, Skip) of
			false -> false;
			Vk -> [Vk|Vec1]
		    end
	    end;
	Vj -> [Vj|Vec]
    end.

next_unbound_skip(V, Vi, Skip) ->
    case varp_nif:next_unbound(V, Vi) of
	false -> false;
	Vj ->
	    case lists:member(Vj, Skip) of
		true -> next_unbound_skip(V, Vj, Skip);
		false -> Vj
	    end
    end.

%% Select a random variables, that is not member of Skip, among
%% variables in range 1..N
%% FIXME: this may loop too long if few unbound variables are available!
next_rand_unbound_skip(V, N, Skip) when N > 0 ->
    J = rand:uniform(N),
    case varp_nif:next_unbound(V, J) of
	false ->
	    next_rand_unbound_skip(V, N, Skip);
	V1 ->
	    case lists:member(V1, Skip) of
		true -> next_rand_unbound_skip(V, N, Skip);
		false -> V1
	    end
    end.

%% utility to get a list of unbound literals
order_all(Vp) ->
    order_all_(Vp,varp_nif:next_unbound(Vp),[]).

order_all_(_Vp,false,Acc) ->
    lists:reverse(Acc);
order_all_(Vp,Xi,Acc) ->
    order_all_(Vp,varp_nif:next_unbound(Vp, Xi), [Xi|Acc]).

phase_all(Vp) ->
    [varp_nif:variable_info(Vp,Vi,phase) || Vi <- order_all(Vp)].
