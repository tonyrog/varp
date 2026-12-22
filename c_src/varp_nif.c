//
// NIF library for running watched literals clauses
//

#ifdef __linux__
#define _GNU_SOURCE
#endif

#if defined(__WIN32__) || defined(_WIN32)
#include <windows.h>
#include <malloc.h>
#endif

#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <stddef.h>
#include <ctype.h>
#include <time.h>
#include <errno.h>
#include <memory.h>
#include <limits.h>
#include <math.h>
#include <float.h>
#include "erl_nif.h"

#define DOUBLE_ORDER
#include "cdlist.h"
#include "slist.h"
#include "dlist.h"
#include "dynarr.h"
#include "dynvar.h"
#include "dynvec.h"
// hash of atoms
#include "atom_hash.h"

#include "xnif_funcs.h"

#define EPSILON (4*FLT_EPSILON) // 1.19e-07

#include "vsn.h"

#ifndef VARP_VSN
#define VARP_VSN "0.0.0-unknown"
#endif

#define DYN_SYMTAB_INIT  8
#define DYN_HASHTAB_INIT 8
#define DYN_UNDO_INIT    7
#define DYN_MARK_INIT    8


// Erlang is 1 based Python is 0 based
#ifdef PYNIF
#define TUPLEINDEX(i) (i)
#else
#define TUPLEINDEX(i) ((i)+1)
#endif

//
// configurations
// NIF_TRACE
// ASSERTIONS         various sanity test in runtime (during test)
// DEBUG              various output during debug
// DEBUG_BCP          print clauses during bcp
// DEBUG_NBCP         print level information during nbcp
// DEBUG_ORDER        print order handling info
// DUMP_ORDER         print order handling info
// VALIDATE_TWL       check TWL data structures after clause changes
// LIT_SIZE           literals are represented as integers, size=8,16,32,64
//

#define LIT_SIZE 32

// #define NIF_TRACE
// #define DEBUG
// #define DEBUG_BCP
// #define DEBUG_NBCP
// #define DEBUG_ORDER
// #define DUMP_ORDER

// #define ASSERTIONS
//#define VALIDATE_TWL
//#define VALIDATE_MODEL


#ifdef ASSERTIONS
// #define NDEBUG
#include <assert.h>
#define ASSERT(x) assert(x)
#else
#define ASSERT(x)
#endif

#define false 0
#define true  1

typedef uint8_t bool_t;

#define ign 2
typedef uint8_t ignore_t;   // true/false/ignore

#if defined(__WIN32__) || defined(_WIN32)
#define TYPEOF(x) decltype(x)
#else
#define TYPEOF(x) __typeof__(x)
#endif

typedef enum {
    q_lifo = 0,
    q_fifo = 1,
    q_recursive = 2
} qtype_t;

typedef enum {
    m_none = 0,
    m_local = 1,
    m_global = 2,
    m_recursive = 3
} minimize_t;

// counters
#define CLAUSE_MON_COUNTER    0   // cp->select
#define CLAUSE_2_COUNTER      1   // cp->select
#define CLAUSE_3_COUNTER      2   // cp->select
#define CLAUSE_N_COUNTER      3   // cp->select
#define BCP_COUNTER           4   // number of bcp
#define CLAUSE_DEAD_COUNTER   5   // count number of dead clauses
#define CONFLICT_COUNTER      6   // number of conflicts
#define PROPAGATION_COUNTER   7   // number of propgations
#define DECISION_COUNTER      8   // number of decisions
#define MARK_COUNTER          9   // number of marks
#define LEARNT_COUNTER        10  // learnt clauses ever (gamma inserts)
#define LEARNT_LITERAL_COUNTER 11 // their literals, for the mean length
#define NUM_COUNTERS 12

// #define COUNT(vp, cnt)
#define COUNT(vp, cnt) vp->counter[(cnt)]++

// use LSB bit to signal negation, this makes it easy
// to use cantor pair encoding since literals have as
// low numbers as possible

typedef enum {
    I_UNDEF = 0,  // 00
    I_BOUND = 1,  // 01
    I_TRUE  = 2,  // 10
    I_FALSE = 3   // 11
} ival_t;

// ival encoding
#define I_UNPACK(x)      ((x)&0x3)
#define I_PACK(x)        ((x)&0x3)
#define I_NEG(x)         ((x)^1)
#define I_CONST(x)       ((x)&2)
#define I_SIGN(x)        ((x)&1)

// literal encoding
#define IMPORT(x)      (((x)<0) ? (((-(x))<<1)|1) : ((x)<<1))
#define EXPORT(y)      (((y)&1) ? -((int)((y)>>1)) : ((int)((y)>>1)))
#define INDEX(x)       ((x)>>1)   // variable index
#define L_NEG(x)       ((x)^1)    // negate literals
#define L_VAR(x)       ((x)&(~1)) // get positive literal (var)
#define L_SIGN(x)      ((x)&1)    // sign=1 if negative, positive otherwise
#define MAKE_LIT(v,neg) (((v)<<1)+(neg))

// Dirty optional since 2.7 and mandatory since 2.12
#if (ERL_NIF_MAJOR_VERSION > 2) || ((ERL_NIF_MAJOR_VERSION == 2) && (ERL_NIF_MINOR_VERSION >= 7))
#ifdef USE_DIRTY_SCHEDULER
#define NIF_FUNC(name,arity,fptr) {(name),(arity),(fptr),(ERL_NIF_DIRTY_JOB_CPU_BOUND)}
#define NIF_DIRTY_FUNC(name,arity,fptr) {(name),(arity),(fptr),(ERL_NIF_DIRTY_JOB_CPU_BOUND)}
#else
#define NIF_FUNC(name,arity,fptr) {(name),(arity),(fptr),(0)}
#define NIF_DIRTY_FUNC(name,arity,fptr) {(name),(arity),(fptr),(ERL_NIF_DIRTY_JOB_CPU_BOUND)}
#endif
#else
#define NIF_FUNC(name,arity,fptr) {(name),(arity),(fptr)}
#define NIF_DIRTY_FUNC(name,arity,fptr) {(name),(arity),(fptr)}
#endif

#define DBG1(...) do { enif_fprintf(stderr, __VA_ARGS__); fflush(stderr); } while(0)
#define DBG0(...)

#ifdef DEBUG
#define DBG(...) do { enif_fprintf(stderr, __VA_ARGS__); fflush(stderr); } while(0)
#else
#define DBG(...)
#endif

#if defined(DEBUG_BCP)
#define DBG_BCP(...) enif_fprintf(stdout, __VA_ARGS__)
#else
#define DBG_BCP(...)
#endif

#if defined(DEBUG_NBCP)
#define DBG_NBCP(...) enif_fprintf(stdout, __VA_ARGS__)
#else
#define DBG_NBCP(...)
#endif

#if defined(DEBUG_ORDER)
#define DBG_ORDER(...) enif_fprintf(stdout, __VA_ARGS__)
#else
#define DBG_ORDER(...)
#endif

#if defined(DEBUG_BCP)
#define PRINT_CLAUSE(vp,msg,cp) print_clause((vp),(msg),(cp))
#else
#define PRINT_CLAUSE(vp,msg,cp)
#endif

#if defined(DEBUG)
#define PRINT_LIT_ARRAY(msg,lit,size) print_lit_array((msg),(lit),(size))
#else
#define PRINT_LIT_ARRAY(msg,lit,size)
#endif

#define UNUSED(x) (void)(x)

static int varp_load(ErlNifEnv* env, void** priv_data, ERL_NIF_TERM load_info);
static int varp_upgrade(ErlNifEnv* env, void** priv_data, void** old_priv_data,
			ERL_NIF_TERM load_info);
static void varp_unload(ErlNifEnv* env, void* priv_data);

#define NIF_LIST \
    NIF( "new",                 1,  varp_new )	 \
    NIF( "clone",               2,  varp_clone ) \
    NIF( "getopt",              2,  varp_getopt )	 \
    NIF( "getopt",              3,  varp_getopt )	 \
    NIF( "setopt",              3,  varp_setopt )	 \
    NIF( "setopt",              4,  varp_setopt )	 \
    NIF( "getstat",             2,  varp_getstat )       \
    NIF( "add_variable",        1,  varp_add_variable )  \
    NIF( "add_variable",        2,  varp_add_variable )  \
    NIF( "add_variable",        3,  varp_add_variable )  \
    NIF( "add_variables",       2,  varp_add_variables ) \
    NIF( "add_variables",       3,  varp_add_variables ) \
    NIF( "add_variables",       4,  varp_add_variables ) \
    NIF( "value",               2,  varp_value ) \
    NIF( "level",               1,  varp_level)	\
    NIF( "bound",               2,  varp_bound )	\
    NIF( "bind",                2,  varp_bind )		\
    NIF( "decide",              2,  varp_decide )	\
    NIF( "assume",              2,  varp_assume )	\
    NIF( "subst",               3,  varp_subst )	      \
    NIF( "implication_clause",  2,  varp_implication_clause ) \
    NIF( "implication_level",   2,  varp_implication_level )  \
    NIF( "conflicting_clause",  2,  varp_conflicting_clause ) \
    NIF( "is_variable",         2,  varp_is_variable ) \
    NIF( "is_bound",            2,  varp_is_bound ) \
    NIF( "is_equal",            3,  varp_is_equal ) \
    NIF( "isused",              2,  varp_is_used ) \
    NIF( "isused",              3,  varp_is_used )   \
    NIF( "isatom",              2,  varp_is_atom ) \
    NIF( "isatom",              3,  varp_is_atom )    \
    NIF( "phase",               2,  varp_phase ) \
    NIF( "set_phase",           2,  varp_set_phase ) \
    NIF( "push",                1,  varp_push_level ) \
    NIF( "pop",                 1,  varp_pop_level ) \
    NIF( "pop",                 2,  varp_pop_level ) \
    NIF( "bcp",                 1,  varp_bcp ) \
    NIF( "bcp",                 2,  varp_bcp )	\
    NIF( "bcp",                 3,  varp_bcp )	\
    NIF( "nbcp",                1,  varp_nbcp ) \
    NIF( "vbcp",                2,  varp_vbcp ) \
    NIF( "vbcp",                3,  varp_vbcp ) \
    NIF( "undo",                1,  varp_undo ) \
    NIF( "undo",                2,  varp_undo ) \
    NIF( "add_rule",            3,  varp_add_rule ) \
    NIF( "add_eq_rule",         4,  varp_add_eq_rule ) \
    NIF( "get_rule",            2,  varp_get_rule ) \
    NIF( "del_rule",            2,  varp_del_rule ) \
    NIF( "rule_count",          1,  varp_rule_count ) \
    NIF( "add_clause",          2,  varp_add_clause ) \
    NIF( "add_clause",          3,  varp_add_clause ) \
    NIF( "get_clause",          2,  varp_get_clause ) \
    NIF( "get_clause",          3,  varp_get_clause ) \
    NIF( "get_clause",          4,  varp_get_clause ) \
    NIF( "get_clause",          5,  varp_get_clause )  \
    NIF( "find_clause",         2,  varp_find_clause ) \
    NIF( "compress_clause",     2,  varp_compress_clause )  \
    NIF( "clause_info",         3,  varp_clause_info )  \
    NIF( "variable_info",       3,  varp_variable_info )  \
    NIF( "literal_info",        3,  varp_literal_info ) \
    NIF( "del_clause",          2,  varp_del_clause )  \
    NIF( "clean_clause",        2,  varp_clean_clause )  \
    NIF( "get_clauses",         2,  varp_get_clauses ) \
    NIF( "get_clauses",         3,  varp_get_clauses ) \
    NIF( "get_decision",        2,  varp_get_decision ) \
    NIF( "get_undo_state",      2,  varp_get_undo_state ) \
    NIF( "get_bindings",        1,  varp_get_bindings )	  \
    NIF( "get_bindings",        2,  varp_get_bindings ) \
    NIF( "get_bindings",        3,  varp_get_bindings ) \
    NIF( "get_bindings",        4,  varp_get_bindings ) \
    NIF( "get_nbindings",       3,  varp_get_nbindings ) \
    NIF( "get_nbindings",       4,  varp_get_nbindings ) \
    NIF( "get_number_of_bindings", 2,  varp_get_number_of_bindings ) \
    NIF( "order_sort",          2,  varp_order_sort ) \
    NIF( "order_sort",          3,  varp_order_sort ) \
    NIF( "order_sort",          4,  varp_order_sort ) \
    NIF( "order_first",         2,  varp_order_first ) \
    NIF( "order_first",         3,  varp_order_first ) \
    NIF( "order_last",          2,  varp_order_last ) \
    NIF( "order_last",          3,  varp_order_last ) \
    NIF( "next_unbound",        1,  varp_next_unbound )  \
    NIF( "next_unbound",        2,  varp_next_unbound )  \
    NIF( "queue_first",         1,  varp_queue_first )	\
    NIF( "queue_next",          2,  varp_queue_next ) \
    NIF( "queue_clear",         1,  varp_queue_clear ) \
    NIF( "add_symbol",          4,  varp_add_symbol) \
    NIF( "find_symbol",         2,  varp_find_symbol ) \
    NIF( "first_symbol",        1,  varp_first_symbol ) \
    NIF( "next_symbol",         2,  varp_next_symbol ) \
    NIF( "del_symbol",          2,  varp_del_symbol) \
    NIF( "push_symbols",        1,  varp_push_symbols) \
    NIF( "pop_symbols",         1,  varp_pop_symbols) \
    NIF( "use_clause",          2,  varp_use_clause ) \
    NIF( "bump",                3,  varp_bump )     \
    NIF( "subscribe",           2,  varp_subscribe ) \
    NIF( "unsubscribe",         1,  varp_unsubscribe ) \
    NIF( "clauseset_size",      2,  varp_clauseset_size ) \
    NIF( "clauseset_offset",    2,  varp_clauseset_offset ) \
    NIF( "clauseset_offset",    3,  varp_clauseset_offset ) \
    NIF( "clauseset_sort",      2,  varp_clauseset_sort )   \
    NIF( "clauseset_first",     2,  varp_clauseset_first )  \
    NIF( "clauseset_next",      2,  varp_clauseset_next )   \
    NIF( "conflict",            3,  varp_conflict )	  \
    NIF( "conflict",            4,  varp_conflict )	  \
    NIF( "minimize",            2,  varp_minimize )	  \
    NIF( "minimize",            3,  varp_minimize )	  \
    NIF( "move_clause",         3,  varp_move_clause ) \
    NIF( "unmark",              1,  varp_unmark ) \
    NIF( "mark",                2,  varp_mark ) \
    NIF( "mark",                3,  varp_mark ) \
    NIF( "intersect_marks",     2,  varp_intersect_marks ) \
    NIF( "intersect_var",       4,  varp_intersect_var ) \
    NIF( "get_marked",          2,  varp_get_marked) \
    NIF( "rand",                1,  varp_rand) \
    NIF( "noop",                1,  varp_noop )

// Declare all nif functions
#ifdef NIF_TRACE
#define NIF(name, arity, func) \
    static ERL_NIF_TERM func(ErlNifEnv* env, int argc,const ERL_NIF_TERM argv[]); \
    static ERL_NIF_TERM trace##_##func##_##arity(ErlNifEnv* env, int argc,const ERL_NIF_TERM argv[]);
#else
#define NIF(name, arity, func) \
    static ERL_NIF_TERM func(ErlNifEnv* env, int argc,const ERL_NIF_TERM argv[]);
#endif

NIF_LIST
#undef NIF

#define MAX_INT32         0x7fffffff
#define MAX_CONFLICTING   1024

#define DEFAULT_MAP_CSIZE  1024
#define DEFAULT_MAP_VSIZE  1024
#define INIT_MAP_VSIZE       (1024*1024)   // max inital size

#define HEAP_BLOCK_SIZE      (512*1024)
#define MAX_HEAP_ALLOC_SIZE  (HEAP_BLOCK_SIZE - sizeof(heap_t))
#define HEAP_ALIGN           sizeof(void*)

#define AMASK(ptr,align) (((intptr_t)(ptr)) & ((align)-1))
#define ALIGN(ptr,align) ((((intptr_t) (ptr))+(align)-1) & ~((align)-1))
#define PAD(ptr,align)   (((align)-AMASK(ptr,align)) & ((align)-1))

#define ABS(x) (((x)<0) ? (-(x)) : (x))

#define	RANDOMDEV	"/dev/urandom"

typedef struct _heap_t
{
    slink_t  link;              // next heap block link
    uint8_t* current;           // must be aligned
    uint8_t* end;
    uint8_t base[0];
} heap_t;

// objects may be slist/dlist or cdlist
typedef struct _object_t
{
    uint8_t data[sizeof(cdlink_t)];
} object_t;

typedef struct _allocator_t
{
    size_t size;         // object size
    slist_t heap_list;   // heaps of data
    slist_t free_list;   // list of free objects
} allocator_t;

// Scheduler thread stacks are small (a dirty scheduler has 40K words
// by default) and a NIF may keep several of these arrays at once, so
// only small arrays go on the stack. The limit is in bytes.
#define ONSTACK_LIMIT (8*1024)

#define ON_STACK(nbytes) ((nbytes) < ONSTACK_LIMIT)

#if defined(__WIN32__) || defined(_WIN32)

#define ALLOC_STACK(onstk,n)  ((onstk) ? _malloca((n)) : malloc((n)))
#define FREE_STACK(onstk,ptr) if ((onstk)) _freea((ptr)); else free((ptr))
#else
#define ALLOC_STACK(onstk,n) ((onstk) ? alloca((n)) : malloc((n)))
#define FREE_STACK(onstk,ptr)  if (!(onstk)) free((ptr))
#endif

#define STK_BEGIN(type,name,n) do { int name##_onstack = ON_STACK(sizeof(type)*(n)); type* name = ALLOC_STACK(name##_onstack,sizeof(type)*(n)); do {
#define STK_LEAVE(name) goto L##name
#define STK_END0(name) } while(0); FREE_STACK(name##_onstack,(name)); } while(0)
#define STK_END(name)  } while(0); L##name: FREE_STACK(name##_onstack,(name)); } while(0)

#if LIT_SIZE == 8
typedef uint8_t lit_t;
#define VLIMIT 0x7e
#elif LIT_SIZE == 16
typedef uint16_t lit_t;
#define VLIMIT 0x7ffe
#elif LIT_SIZE == 32
typedef uint32_t lit_t;
#define VLIMIT 0x07ffffff
#elif LIT_SIZE == 64
typedef uint64_t lit_t;
#define VLIMIT 0x07ffffff
#endif

#define LIT_TRUE   ((lit_t)0)
#define LIT_FALSE  ((lit_t)1)
#define LIT_NONE   ((lit_t)-1)

typedef uint16_t markbits_t;

#define VAR_MARKL   0x0001  // literal is on mark stack
#define VAR_MARK0   0x0002
#define VAR_MARK1   0x0004
#define VAR_MARKN   0x0008
#define LIT_MARK0   0x0010
#define LIT_MARK1   0x0020
#define LIT_MARK2   0x0040
#define MAX_BCP_DEPTH 1000   // recursive propagation, then fall back to the stack
#define VAR_ATOM    0x0100
#define VAR_USED    0x0200
#define LIT_MARKU   0x0400  // all marked


// A watch: clause cp watches the literal whose vector this entry sits
// in; blocker is the OTHER watched literal of cp (may be stale after
// that watch moved, a stale blocker is only ever false, never wrong).
// When the blocker is true the clause is satisfied and is not loaded.
typedef struct _watch_t
{
    struct _clause_t* cp;
    lit_t blocker;
} watch_t;

// A pseudo-Boolean rule (pbrule_t below) watches every literal of
// its sum; the entry carries the coefficient, so the counter moves
// without loading the rule.
struct _pbrule_t;
typedef struct _pbwatch_t
{
    struct _pbrule_t* rp;
    uint64_t a;
} pbwatch_t;

// An equality watches both ways: an entry whose coefficient has bit 63
// set sits on the negation of its term, the event is the term made
// true; a == 0 (bit 63 or not) is the guard of an equality.
#define PBW_TRUE  (1ULL << 63)
#define PBW_A(a)  ((a) & ~PBW_TRUE)

typedef struct _literal_t
{
    watch_t* ws;               // clauses watching this literal
    uint32_t nws;              // number of entries in ws
    uint32_t cws;              // capacity of ws
    pbwatch_t* pws;            // rules whose sum has this literal
    uint32_t npws;
    uint32_t cpws;
    dynarray_t* xref;          // (cix_t) cross references when enabled
    dynarray_t* sref;          // (sref_t) list of symbol/pos references
} literal_t;

typedef uint32_t cix_t;             // clause index type <<set:2,index:30>>
typedef int32_t  pos_t;             // literal position type (-1 = invalid)
#define CLAUSE_NONE  ((cix_t) -1)
#define CLAUSE_TRUE  ((cix_t) -2)   // never stored, just returned
#define CLAUSE_FALSE ((cix_t) -3)   // never stored, just returned
#define MAKE_CIX(si,ix)  ((((cix_t)(si))<<30)|(ix))
#define GET_SI(cix)      ((int)(((cix)>>30) & 3))
#define GET_IX(cix)      ((cix)&0x3FFFFFFFL)

// A rule as a reason: a cix in ALPHA with bit 29 set, a range the
// learnt set never reaches; the sentinels above are excluded.  Where a
// reason is read (conflict analysis, minimize) reason_clause/3 builds
// the rule's explanation for the occasion, get_clause gives NULL.
#define PB_FLAG          ((cix_t)1 << 29)
#define MAKE_PB_CIX(rix) MAKE_CIX(ALPHA, PB_FLAG | (rix))
#define IS_PB_CIX(cix)   ((((cix) >> 29) == 7) && ((cix) < CLAUSE_FALSE))
#define PB_RIX(cix)      (GET_IX(cix) & (PB_FLAG-1))

typedef struct _sref_t
{
    struct _symbol_t* sp;
    uint32_t pos;
} sref_t;

#define LIT_POS 0
#define LIT_NEG 1

typedef struct _varlev_t
{
    cix_t   implication_clause;    
    int32_t level;
    ival_t  phase;
    uint32_t tpos;                 // position on the trail (over all levels)
} varlev_t;

typedef struct _variable_t     // :cdlink_t in cdlist_t
{
    cdlink_t link;
    uint32_t ix;                 // variable index
    lit_t    bl;                 // bound literal | LIT_NONE
    double   act;                // VSIDS activity (decay mode)
    uint32_t rank;               // position in order list, tie break
    int32_t  hpos;               // index in activity heap or -1
    literal_t lit[2];            // literal containers LIT_POS=0 LIT_NEG=1
} variable_t;

typedef struct _symbol_t // :dlink - dlist
{
    dlink_t link;
    uint32_t hvalue;          // symbol hash
    struct {
	unsigned is_scalar:1; // if simple variable
	unsigned tab:8;       // symbol table index 
    };
    uint8_t* name;            // name (from iolist)
    size_t   namelen;         // name len 
    uint8_t* index;           // index data (from external... format)
    size_t   indexlen;        // index data len
    ERL_NIF_TERM type;        // type = (bool,uint,int,bit ... other)
    dynvar(lit_t*, lit);      // array of literals
} symbol_t;


// #define USE_CLAUSE_SEGMENTS
#define CLAUSE_BITS    24
#define MAX_CLAUSE_SEGMENT_SIZE ((1 << CLAUSE_BITS)-1)
#define MAX_CLAUSE_OFFSET MAX_CLAUSE_SEGMENT_SIZE
#define DEF_SEGMENT_SIZE (1 << 20)

// clauses are malloc aligned, nothing depends on it any more
#define CLAUSE_ALIGNMENT 16

typedef struct _clause_t
{
    cix_t      cix;          // clause id (index) 0..n-1  (<< 1)
    uint32_t   size;         // number of literals (used) in lit
    uint32_t   lsize;        // number of literals (allocated) in lit
    uint32_t hvalue;         // clause hash value
    struct {
	unsigned offset:CLAUSE_BITS;  // offset to segment start
	unsigned dead:1;      // clause is dead
	unsigned conflict:1;  // conflict list
	unsigned watched:1;   // clause is watched
	unsigned unwatch:1;   // clause is scheduled to be unwatched
	unsigned delete:1;    // marked for deletion
	unsigned dynamic:1;   // not in a segment
	unsigned mon:1;       // monitor clause
	unsigned pbtmp:1;     // a rule's reason, built for one analysis
	// unsigned select:2;    // 0=mon,1=2-clause,2=3-clause,3=n_clause	
    };
    uint64_t stamp;          // last used time (bcp_counter clock)
    lit_t lit[];             // literal array
} clause_t;

// A pseudo-Boolean rule: sum a_i*l_i >= c, a_i > 0, c > 0, the terms by
// coefficient descending (doc/PB.md).  slack is the sum of the
// coefficients of the terms not false -- what the sum can still
// reach.  It is moved on every assignment and undone with it
// (pb_assign/pb_unassign), so no scan on backtrack.  Below c the rule
// conflicts; a term with a > slack - c is implied true.  The rule
// watches every literal of its sum.
typedef struct _pbterm_t
{
    lit_t    l;
    uint64_t a;             // at most 2^62, the sum of them below 2^63
} pbterm_t;

// An equality, sum a_i*l_i = c guarded by g (g <-> the sum is c), is
// the same object with eq set and the column propagator of doc/PB.md:
// column j holds the terms whose coefficient has bit j, counted as
// true and undecided, and a sweep up and down the columns with carry
// intervals gives the adder's bit propagation and the bounds in one.
typedef struct _pbcol_t
{
    uint32_t ntrue;          // terms true in the column
    uint32_t nundef;         // terms undecided in the column
    uint32_t off;            // first index in cterm
    uint32_t cnt;            // number of terms in the column
} pbcol_t;

#define PB_MAX_COL 64

typedef struct _pbrule_t
{
    uint32_t rix;            // index in vp->rules
    uint32_t n;              // number of terms
    uint64_t c;              // the bound
    uint64_t slack;          // sum of a over the terms not false
    struct {
	unsigned conflict:1; // in conflicting_clauses
	unsigned eq:1;       // sum a_i*l_i = c, guarded by g
    };
    lit_t     g;             // eq: the guard, LIT_TRUE for an assertion
    uint32_t  ncol;          // eq: the columns of the sum, 0..ncol-1
    uint32_t  nundef;        // eq: terms undecided
    uint64_t  sum;           // eq: sum of a over the terms true
    pbcol_t*  col;           // eq: ncol columns
    uint32_t* cterm;         // eq: term indexes grouped by column
    pbterm_t t[];
} pbrule_t;

#define MAX_CLAUSE_LENGTH ((MAX_CLAUSE_SEGMENT_SIZE-CLAUSE_ALIGNMENT)/sizeof(clause_t))

// clause_t storage
typedef struct _clause_segment_t  // :slink_t in slist
{
    struct _clause_segment_t* next;
    uint32_t nallocated;  // number of clauses stored
    uint32_t ndeleted;    // number of clauses marked for deletion
    uint32_t size;        // number of bytes allocated in data
    int      si;          // segment index = DELTA/GAMMA/BETA/ALPHA
    uint8_t* ptr;         // allocation point
    uint8_t* end;         // end of data point
    uint8_t  data[];      // clause data storage
} clause_segment_t;

// hash structure
typedef struct _hlink_t // :slink_t in slist_t
{
    slink_t link;
    uint32_t hvalue;
    cix_t cix;
} hlink_t;

typedef enum {
    uUNDEF   = 0,
    uSET     = 1,
    uTOGGLE  = 2,
    uDONE    = 3
} bnd_state_t;

typedef struct _bindings_t
{
    lit_t decision;            // decision literal or L_FALSE
    ival_t value;              // decision value
    bnd_state_t t;             // used by undo
    int    offs;               // start offset in vp->bnd_map
    int    size;               // number of bindings from offset
} bindings_t;

#define bindings_at(vp,level) ((vp)->bnd_map + (vp)->bnd[level].offs)
#define bindings(vp,up) (vp->bnd_map + (up)->offs)

typedef struct arc4_stream_t {
    uint8_t i;
    uint8_t j;
    uint8_t s[256];
} arc4_stream_t;

// flags
#define SUB_FLAG_VAR         0x0001    // report variable bindings (level 0)
#define SUB_FLAG_ATOM        0x0002    // only report "atom" bindings
#define SUB_FLAG_NUM_VARS    0x0010    // report number of variables
#define SUB_FLAG_NUM_BOUND   0x0020    // report number of bound variables
#define SUB_FLAG_NUM_CLAUSES 0x0040    // report number of clauses
#define SUB_FLAG_NUM_DEAD    0x0080    // report number of dead clauses
#define SUB_FLAG_MAX_LEVEL   0x0100    // report max level sinc last
#define SUB_FLAG_MAX_BOUND   0x0200    // report max bound variables since last
#define SUB_FLAG_NUM_SUBST   0x0400    // report number of susbstitutions
#define SUB_FLAG_MIN_LEVEL   0x0100    // report min level (at conflict)
#define SUB_FLAG_NUM_CONFL   0x0200    // report number of conflicts
#define SUB_FLAG_NUM_PROP    0x0400    // report number of propagations
#define SUB_FLAG_NUM_DECI    0x0800    // report number of decisions
#define SUB_FLAG_NUM_BCP     0x1000    // report number of decisions

typedef struct _subscription_t {   // :dlink_t in dlist_t
    dlink_t link;
    ErlNifPid pid;                 // the subscriber pid
    ErlNifMonitor mon;             // monitor the pid
    uint32_t      flags;           // subscription flags
} subscription_t;

#define DELTA 0    // permanent clause set
#define GAMMA 1    // learnt clause set
#define BETA  2    // temporary clause set
#define ALPHA 3    // temporary clause set

#define NUM_CSET 4


typedef struct _varp_config_t
{
    qtype_t  qtype;      // literal queue is fifo/lifo/recursive
    bool_t   xref;       // xref used or not
    bool_t   hash;       // clause has or not
    bool_t   vsids;      // variable state independent decaying sum
    double   decay;      // activity decay per conflict, 0 = order list mode
    bool_t   use_phase;  // use saved phase
    bool_t   all_used;   // all variables are used
    ival_t   init_phase; // initial phase selection (TRUE|FALSE|UNDEF)
    size_t   vsize;
    size_t   csize;
    uint64_t seed;
    // config used by high level but passed in varp resource structure
    ignore_t carry;      // carry must be true/false/ignore
    ignore_t borrow;     // borrow must be true/false/ignore
    ignore_t overflow;   // borrow must be true/false/ignore
    ignore_t divz;       // division by zero must be true/false/ignore
    bool_t   icase;
} varp_config_t;

typedef struct _varp_new_opt_t {
    varp_config_t config;
} varp_new_opt_t;

typedef struct _varp_clone_opt_t {
    varp_config_t config;
    // one bit per clauseset to clone
    // default = (1 << DELTA)
    int clauseset;
    // clone all bindings upto level (including)
    int level;
    // clone queue
    bool_t queue;
} varp_clone_opt_t;

typedef struct _varp_option_t {
    ERL_NIF_TERM key;    // atom
    uint8_t*     data;   // binary data
    size_t       size;   // binary len
} varp_option_t;

#define MAX_NUM_SYMSTACKS 16

typedef struct _symtab_t {
    size_t       snum;          // number of symbols in symbol hash table
    dynvar(dlist_t*,symtab);    // symbol hash table (of symbol_t*)
} symtab_t;

typedef struct _varp_t {
    varp_config_t opt;        // varp configs
    dynvar(varp_option_t*, xopt); // external options stored here
    uint32_t cnum[NUM_CSET];  // number of clauses (not counting holes)
    uint32_t coffs[NUM_CSET]; // offset for clause iterator
    uint32_t cfree[NUM_CSET]; // number of clauses marked as free
    uint32_t cdead[NUM_CSET]; // number of dead clauses (level=0)

    uint64_t counter[NUM_COUNTERS];

    int num_conflicting;      // number of conflicting clauses saved
    int max_conflicting;      // max number of conflicting <= MAX_CONFLICTING
    cix_t conflicting_clauses[MAX_CONFLICTING];

    dynvar(variable_t**, var_map);
    dynvar(lit_t*,       bnd_map);  // literal value bindings

    dynvar(markbits_t*, lit_mark);  // mark bits for every literal
    dynvar(uint8_t*, lit_value); // ivals for every lit_t value
    uint16_t*    lit_overlay;    // literal overlay access (not neg and pos)
    dynvar(varlev_t*, var_lev);  // implication clause (reason)/level and phase

    dynvar(lit_t*, mark_stack);  // list/stack of marked variables

    int          symtop;        // top of symbol stack
    symtab_t     symstack[MAX_NUM_SYMSTACKS]; // stack of symbol tables
    
//    size_t       snum;          // number of symbols in symbol hash table
//    dynvar(dlist_t*,symtab);    // symbol hash table (of symbol_t*)

    
    size_t       hnum;          // number of clauses in clause hashtab
    dynvar(slist_t*,hashtab);   // clause hash table (of hlink_t*)
    dynvec(clause_t**,clauseset,NUM_CSET); // array of clausesets, entries may be null
    size_t num_segs;
    clause_segment_t* clauseseg[NUM_CSET];  // allocation sets
    cdlist_t     order_list;    // doubly linked order list
    variable_t*  top;           // first unbound variable
    dynvar(uint32_t*, heap);    // activity heap of variable indices (decay mode)
    double       var_inc;       // current activity increment
    int          heap_dirty;    // rebuild heap from the order list before use

    dynvar(clause_t**, unwatch); // clauses to unwatch (check after bcp) 
    dynvar(bindings_t*,bnd);     // stack of bindings, one for each level
    size_t       num_bound;     // #bound variables (not current level)
    size_t       num_subst;     // #substitions < #bound
    size_t       max_bound;     // max bound variables since last check
    int32_t      level;         // current undo level
    int32_t      max_level;     // statistics max level since last check
    int32_t      min_level;     // statistics min level since last check

    int qhead;                  // fifo: trail index of next literal to propagate
    dynvar(lit_t*, qs);         // lifo/recursive: stack of literals to propagate
    int qn;                     // number of literals on qs

    variable_t constant;

    arc4_stream_t as;              // random stream
    uint8_t asb;                   // random byte for init_phase=UNDEF
    int phase_shift;               // shift counter
    int report_index;              // next index to report for log_permanent
    dlist_t subs;                  // list of subscriptions

    ErlNifEnv*      msg_env;       // message environment
    ErlNifEnv*      caller_env;    // message environment

    dynvar(lit_t*, tlit);          // temporary clause
    dynvar(lit_t*, ulit);          // temporary clause
    dynvar(pbrule_t**, rules);     // pseudo-Boolean rules, NULL where deleted
    dynvar(lit_t*, plit);          // a rule's reason under construction

    allocator_t dyn_allocator;     // heap storage for dyn_t
    allocator_t var_allocator;     // heap storage for variable_t
    allocator_t sym_allocator;     // heap storage for symbols_t
    allocator_t sub_allocator;     // heap storage for subscription_t
    allocator_t hlink_allocator;   // heap storage for hlink_t
} varp_t;

static clause_t* clause_dyn_alloc(varp_t* vp, size_t size);
static int pb_clone(varp_t* vp, varp_t* vp0);
static void pb_free(pbrule_t* rp);
static int pb_subst(varp_t* vp, lit_t xl, lit_t yl);
static int pb_eq_sweep(pbrule_t* rp, const uint32_t* T, const uint32_t* U, int down, ival_t* pin);
static void pb_merge(pbterm_t* t, uint32_t* mp, int64_t* cp);
static int pb_cmp_coef(const void* a, const void* b);

#define LL_TRUE(vp)    (&(vp)->constant.lit[LIT_POS])
#define LL_FALSE(vp)   (&(vp)->constant.lit[LIT_NEG])


#define MIN(a,b) (((a)<(b)) ? (a) : (b))
#define MAX(a,b) (((a)>(b)) ? (a) : (b))
#define SWAP_INT(a,b) do { \
	int _t = (a); a=(b); b=(_t);		\
    } while(0)

ErlNifResourceType* varp_res;

static cix_t add_clause_array(varp_t* vp, int si,
			      lit_t* lit, size_t size, bool_t put_unit);

void print_clause(varp_t* vp, char* label, clause_t* cp);
void print_lit_array(char* label, lit_t* lit, size_t size);

static char* bnd_state_name[] = {
    [uUNDEF]  = "undef",
    [uSET]    = "set",
    [uTOGGLE] = "toggle",
    [uDONE]   = "done"
};


#ifdef NIF_TRACE
#define NIF(name,arity,func) NIF_FUNC(name, arity, trace##_##func##_##arity),
#else
#define NIF(name,arity,func) NIF_FUNC(name, arity, func),
#endif

ErlNifFunc varp_funcs[] =
{
    NIF_LIST
};
#undef NIF

// Atom macros
#define ATOM(name) atm_##name

#define DECL_ATOM(name) \
    ERL_NIF_TERM atm_##name = 0

// require env in context (ugly)
#define LOAD_ATOM(name)			\
    atm_##name = enif_make_atom(env,#name)

#define LOAD_ATOM_STRING(name,string)			\
    atm_##name = enif_make_atom(env,string)

#define EQUAL_KEY(env, name, arg)				\
    (((arg) == ATOM(name)) || (equal_string(env, ATOM(name), arg)))

DECL_ATOM(user);
DECL_ATOM(system);
// Exceptions
DECL_ATOM(arg0);
DECL_ATOM(arg1);
DECL_ATOM(arg2);
DECL_ATOM(arg3);
DECL_ATOM(arg4);
DECL_ATOM(system_limit);
DECL_ATOM(memory_limit);
DECL_ATOM(internal1);
DECL_ATOM(internal2);

DECL_ATOM(alpha);
DECL_ATOM(atom);
DECL_ATOM(beta);
DECL_ATOM(bcp_counter);
DECL_ATOM(clause_2_counter);
DECL_ATOM(clause_3_counter);
DECL_ATOM(clause_d_counter);
DECL_ATOM(clause_n_counter);
DECL_ATOM(clause_m_counter);
DECL_ATOM(conflict_counter);
DECL_ATOM(propagation_counter);
DECL_ATOM(decision_counter);
DECL_ATOM(mark_counter);
DECL_ATOM(conflict);
DECL_ATOM(dead);
DECL_ATOM(default);
DECL_ATOM(delta);
DECL_ATOM(done);
DECL_ATOM(error);
DECL_ATOM(exclamation_mark);
DECL_ATOM(false);
DECL_ATOM(fifo);
DECL_ATOM(flags);
DECL_ATOM(gamma);
DECL_ATOM(hash);
DECL_ATOM(ignore);
DECL_ATOM(implication);
DECL_ATOM(implication_clause);
DECL_ATOM(inqueue);
DECL_ATOM(is_atom);
DECL_ATOM(is_used);
DECL_ATOM(jump);
DECL_ATOM(length);
DECL_ATOM(level);
DECL_ATOM(lifo);
DECL_ATOM(literal);
DECL_ATOM(literal_integer);
DECL_ATOM(literal_size);
DECL_ATOM(local);
DECL_ATOM(global);
DECL_ATOM(mark);
DECL_ATOM(max_bound);
DECL_ATOM(max_conflicting);
DECL_ATOM(max_level);
DECL_ATOM(min_level);
DECL_ATOM(number_of_bound_variables);
DECL_ATOM(number_of_clauses);
DECL_ATOM(number_of_conflicting_clauses);
DECL_ATOM(number_of_dead_clauses);
DECL_ATOM(number_of_learnt_clauses);
DECL_ATOM(learnt_counter);
DECL_ATOM(learnt_literal_counter);
DECL_ATOM(number_of_fixed_variables);
DECL_ATOM(number_of_subst_variables);
DECL_ATOM(number_of_unbound_variables);
DECL_ATOM(number_of_variables);
DECL_ATOM(number_of_conflicts);
DECL_ATOM(number_of_propagations);
DECL_ATOM(number_of_decisions);
DECL_ATOM(number_of_bcps);
DECL_ATOM(off);
DECL_ATOM(phase);
DECL_ATOM(init_phase);
DECL_ATOM(qtype);
DECL_ATOM(queue);
DECL_ATOM(recursive);
DECL_ATOM(reset);
DECL_ATOM(set);
DECL_ATOM(size);
DECL_ATOM(status);
DECL_ATOM(symbol);
DECL_ATOM(toggle);
DECL_ATOM(true);
DECL_ATOM(turbo);
DECL_ATOM(undefined);
DECL_ATOM(unit);
DECL_ATOM(use);
DECL_ATOM(use_phase);
DECL_ATOM(all_used);
DECL_ATOM(value_packing);
DECL_ATOM(variable);
DECL_ATOM(varp);
DECL_ATOM(watch);
DECL_ATOM(xref);
DECL_ATOM(vsids);
DECL_ATOM(decay);
DECL_ATOM(none);
DECL_ATOM(log2);
DECL_ATOM(log10);
// DECL_ATOM(rank);
DECL_ATOM(next);
DECL_ATOM(version);
DECL_ATOM(seed);
DECL_ATOM(carry);
DECL_ATOM(borrow);
DECL_ATOM(overflow);
DECL_ATOM(divz);
DECL_ATOM(icase);
// sort
DECL_ATOM(identity);
DECL_ATOM(p_identity);
DECL_ATOM(n_identity);
DECL_ATOM(e_identity);
DECL_ATOM(random);
DECL_ATOM(p_random);
DECL_ATOM(n_random);
DECL_ATOM(e_random);
DECL_ATOM(degree);
DECL_ATOM(p_degree);
DECL_ATOM(n_degree);
DECL_ATOM(e_degree);
DECL_ATOM(rank);
DECL_ATOM(p_rank);
DECL_ATOM(n_rank);
DECL_ATOM(e_rank);
// memory stats
DECL_ATOM(memory_literal_size);
DECL_ATOM(memory_clause_size);
DECL_ATOM(memory_variable_size);
DECL_ATOM(memory_symbol_size);
DECL_ATOM(memory_size);

#define VARP_ALLOC(n)       enif_alloc((n))
#define VARP_REALLOC(ptr,n) enif_realloc((ptr),(n))
#define VARP_FREE(ptr)      enif_free((ptr))


// hashed varp atoms
enum {
    OPT_SIZE,
    OPT_MAX_CONFLICTING,
    OPT_XREF,
    OPT_VSIDS,
    OPT_DECAY,
    OPT_HASH,
    OPT_QTYPE,
    OPT_USE_PHASE,
    OPT_ALL_USED,
    OPT_INIT_PHASE,
    OPT_SEED,
    OPT_CARRY,
    OPT_BORROW,
    OPT_OVERFLOW,
    OPT_DIVZ,
    OPT_ICASE,
    OPT_LAST
};

helem_t opt_elems[] =
{
    HELEM(ATOM(size), OPT_SIZE),
    HELEM(ATOM(max_conflicting), OPT_MAX_CONFLICTING),
    HELEM(ATOM(xref), OPT_XREF),
    HELEM(ATOM(vsids), OPT_VSIDS),
    HELEM(ATOM(decay), OPT_DECAY),
    HELEM(ATOM(hash), OPT_HASH),    
    HELEM(ATOM(qtype), OPT_QTYPE),
    HELEM(ATOM(use_phase), OPT_USE_PHASE),
    HELEM(ATOM(all_used), OPT_ALL_USED),
    HELEM(ATOM(init_phase), OPT_INIT_PHASE),
    HELEM(ATOM(seed), OPT_SEED),
    HELEM(ATOM(carry), OPT_CARRY),
    HELEM(ATOM(borrow), OPT_BORROW),
    HELEM(ATOM(overflow), OPT_OVERFLOW),
    HELEM(ATOM(divz), OPT_DIVZ),
    HELEM(ATOM(icase), OPT_ICASE),
    { .next = NULL, .atm_ptr = NULL, .enm = 0, .hval = 0}    
};

#define OPT_HASH_SIZE     (2*(sizeof(opt_elems)/sizeof(helem_t))+1)
// #define MAX_OPT (2*OPT_LAST)

enum {
    STAT_LEVEL,
    STAT_SIZE,
    STAT_BCP_COUNTER,
    STAT_NUMBER_OF_BCPS,
    STAT_CONFLICT_COUNTER,
    STAT_NUMBER_OF_CONFLICTS,
    STAT_NUMBER_OF_PROPAGATIONS,
    STAT_NUMBER_OF_DECISIONS,
    STAT_CLAUSE_N_COUNTER,
    STAT_CLAUSE_M_COUNTER,
    STAT_CLAUSE_2_COUNTER,
    STAT_CLAUSE_3_COUNTER,
    STAT_CLAUSE_D_COUNTER,
    STAT_MARK_COUNTER,
    STAT_DECISION_COUNTER,
    STAT_NUMBER_OF_CONFLICTING_CLAUSES,
    STAT_NUMBER_OF_VARIABLES,
    STAT_NUMBER_OF_CLAUSES,
    STAT_NUMBER_OF_DEAD_CLAUSES,
    STAT_NUMBER_OF_LEARNT_CLAUSES,
    STAT_LEARNT_COUNTER,
    STAT_LEARNT_LITERAL_COUNTER,
    STAT_NUMBER_OF_FIXED_VARIABLES,
    STAT_NUMBER_OF_SUBST_VARIABLES,
    STAT_NUMBER_OF_BOUND_VARIABLES,
    STAT_NUMBER_OF_UNBOUND_VARIABLES,
    STAT_MAX_LEVEL,
    STAT_MIN_LEVEL,
    STAT_MAX_BOUND,
    STAT_MEMORY_LITERAL_SIZE,
    STAT_MEMORY_VARIABLE_SIZE,
    STAT_MEMORY_CLAUSE_SIZE,
    STAT_MEMORY_SYMBOL_SIZE,
    STAT_MEMORY_SIZE,
    STAT_VERSION,
    STAT_LITERAL_SIZE,
    STAT_LITERAL_INTEGER,
    STAT_VALUE_PACKING,
    STAT_LAST
};

helem_t stat_elems[] =
{
    HELEM(ATOM(level), STAT_LEVEL),
    HELEM(ATOM(size), STAT_SIZE),
    HELEM(ATOM(bcp_counter), STAT_BCP_COUNTER),
    HELEM(ATOM(number_of_bcps), STAT_NUMBER_OF_BCPS),
    HELEM(ATOM(conflict_counter), STAT_CONFLICT_COUNTER),
    HELEM(ATOM(number_of_conflicts), STAT_NUMBER_OF_CONFLICTS),
    HELEM(ATOM(number_of_propagations), STAT_NUMBER_OF_PROPAGATIONS),
    HELEM(ATOM(number_of_decisions), STAT_NUMBER_OF_DECISIONS),
    HELEM(ATOM(clause_n_counter), STAT_CLAUSE_N_COUNTER),
    HELEM(ATOM(clause_m_counter), STAT_CLAUSE_M_COUNTER),
    HELEM(ATOM(clause_2_counter), STAT_CLAUSE_2_COUNTER),
    HELEM(ATOM(clause_3_counter), STAT_CLAUSE_3_COUNTER),
    HELEM(ATOM(clause_d_counter), STAT_CLAUSE_D_COUNTER),
    HELEM(ATOM(mark_counter), STAT_MARK_COUNTER),
    HELEM(ATOM(decision_counter), STAT_DECISION_COUNTER),
    HELEM(ATOM(number_of_conflicting_clauses), STAT_NUMBER_OF_CONFLICTING_CLAUSES),
    HELEM(ATOM(number_of_variables), STAT_NUMBER_OF_VARIABLES),
    HELEM(ATOM(number_of_clauses), STAT_NUMBER_OF_CLAUSES),
    HELEM(ATOM(number_of_dead_clauses), STAT_NUMBER_OF_DEAD_CLAUSES),
    HELEM(ATOM(number_of_learnt_clauses), STAT_NUMBER_OF_LEARNT_CLAUSES),
    HELEM(ATOM(learnt_counter), STAT_LEARNT_COUNTER),
    HELEM(ATOM(learnt_literal_counter), STAT_LEARNT_LITERAL_COUNTER),
    HELEM(ATOM(number_of_fixed_variables), STAT_NUMBER_OF_FIXED_VARIABLES),
    HELEM(ATOM(number_of_subst_variables), STAT_NUMBER_OF_SUBST_VARIABLES),
    HELEM(ATOM(number_of_bound_variables), STAT_NUMBER_OF_BOUND_VARIABLES),    
    HELEM(ATOM(number_of_unbound_variables), STAT_NUMBER_OF_UNBOUND_VARIABLES),
    HELEM(ATOM(max_level), STAT_MAX_LEVEL),
    HELEM(ATOM(min_level), STAT_MIN_LEVEL),
    HELEM(ATOM(max_bound), STAT_MAX_BOUND),
    HELEM(ATOM(memory_literal_size), STAT_MEMORY_LITERAL_SIZE),
    HELEM(ATOM(memory_variable_size), STAT_MEMORY_VARIABLE_SIZE),
    HELEM(ATOM(memory_clause_size), STAT_MEMORY_CLAUSE_SIZE),
    HELEM(ATOM(memory_symbol_size), STAT_MEMORY_SYMBOL_SIZE),
    HELEM(ATOM(memory_size), STAT_MEMORY_SIZE),
    HELEM(ATOM(version), STAT_VERSION),
    HELEM(ATOM(literal_size), STAT_LITERAL_SIZE),
    HELEM(ATOM(literal_integer), STAT_LITERAL_INTEGER),
    HELEM(ATOM(value_packing), STAT_VALUE_PACKING),
    { .next = NULL, .atm_ptr = NULL, .enm = 0, .hval = 0}    
};

#define STAT_HASH_SIZE (2*(sizeof(stat_elems)/sizeof(helem_t))+1)


// hashed variable info atoms
enum {
    VARINFO_IMPLICATION,
    VARINFO_IMPLICATION_CLAUSE,
    VARINFO_LEVEL,
    VARINFO_PHASE,
    VARINFO_IS_ATOM,
    VARINFO_IS_USED,
    VARINFO_DEGREE,
    VARINFO_SYMBOL,
    VARINFO_LAST
};

helem_t varinfo_elems[] =
{
    HELEM(ATOM(implication), VARINFO_IMPLICATION),
    HELEM(ATOM(implication_clause), VARINFO_IMPLICATION_CLAUSE),
    HELEM(ATOM(level), VARINFO_LEVEL),
    HELEM(ATOM(phase), VARINFO_PHASE),
    HELEM(ATOM(is_atom), VARINFO_IS_ATOM),
    HELEM(ATOM(is_used), VARINFO_IS_USED),
    HELEM(ATOM(degree), VARINFO_DEGREE),
    HELEM(ATOM(symbol), VARINFO_SYMBOL),
    { .next = NULL, .atm_ptr = NULL, .enm = 0, .hval = 0}    
};

#define VARINFO_HASH_SIZE (2*(sizeof(varinfo_elems)/sizeof(helem_t))+1)


// hashed literal info atoms
enum {
    LITINFO_MARK,
    LITINFO_INQUEUE,
    LITINFO_DEGREE,
    LITINFO_XREF,
    LITINFO_SYMBOL,
    LITINFO_LAST
};

helem_t litinfo_elems[] =
{
    HELEM(ATOM(mark), LITINFO_MARK),
    HELEM(ATOM(inqueue), LITINFO_INQUEUE),
    HELEM(ATOM(degree), LITINFO_DEGREE),
    HELEM(ATOM(xref), LITINFO_XREF),
    HELEM(ATOM(symbol), LITINFO_SYMBOL),
    { .next = NULL, .atm_ptr = NULL, .enm = 0, .hval = 0}    
};

#define LITINFO_HASH_SIZE (2*(sizeof(litinfo_elems)/sizeof(helem_t))+1)


// hashed clause info atoms
enum {
    CLINFO_LENGTH,
    CLINFO_JUMP,
    CLINFO_STATUS,
    CLINFO_WATCH,
    CLINFO_SET,
    CLINFO_LAST
};

helem_t clinfo_elems[] =
{
    HELEM(ATOM(length), CLINFO_LENGTH),
    HELEM(ATOM(jump), CLINFO_JUMP),
    HELEM(ATOM(status), CLINFO_STATUS),
    HELEM(ATOM(watch), CLINFO_WATCH),
    HELEM(ATOM(set), CLINFO_SET),
    { .next = NULL, .atm_ptr = NULL, .enm = 0, .hval = 0}
};

#define CLINFO_HASH_SIZE (2*(sizeof(clinfo_elems)/sizeof(helem_t))+1)


// hashed sub atoms
enum {
    SUB_VARIABLE,
    SUB_ATOM,
    SUB_NUMBER_OF_VARIABLES,
    SUB_NUMBER_OF_BOUND_VARIABLES,
    SUB_NUMBER_OF_SUBST_VARIABLES,
    SUB_NUMBER_OF_CLAUSES,
    SUB_NUMBER_OF_DEAD_CLAUSES,
    SUB_MAX_LEVEL,
    SUB_MAX_BOUND,
    SUB_MIN_LEVEL,
    SUB_NUMBER_OF_CONFLICTS,
    SUB_NUMBER_OF_PROPAGATIONS,
    SUB_NUMBER_OF_DECISIONS,
    SUB_NUMBER_OF_BCPS,
    SUB_LAST
};

helem_t sub_elems[] =
{
    HELEM(ATOM(variable), SUB_VARIABLE),
    HELEM(ATOM(atom), SUB_ATOM),
    HELEM(ATOM(number_of_variables), SUB_NUMBER_OF_VARIABLES),
    HELEM(ATOM(number_of_bound_variables), SUB_NUMBER_OF_BOUND_VARIABLES),
    HELEM(ATOM(number_of_subst_variables), SUB_NUMBER_OF_SUBST_VARIABLES),
    HELEM(ATOM(number_of_clauses), SUB_NUMBER_OF_CLAUSES),
    HELEM(ATOM(number_of_dead_clauses), SUB_NUMBER_OF_DEAD_CLAUSES),
    HELEM(ATOM(max_level), SUB_MAX_LEVEL),
    HELEM(ATOM(max_bound), SUB_MAX_BOUND),
    HELEM(ATOM(min_level), SUB_MIN_LEVEL),
    HELEM(ATOM(number_of_conflicts), SUB_NUMBER_OF_CONFLICTS),
    HELEM(ATOM(number_of_propagations), SUB_NUMBER_OF_PROPAGATIONS),
    HELEM(ATOM(number_of_decisions), SUB_NUMBER_OF_DECISIONS),
    HELEM(ATOM(number_of_bcps), SUB_NUMBER_OF_BCPS),
    { .next = NULL, .atm_ptr = NULL, .enm = 0, .hval = 0}
};

#define SUB_HASH_SIZE (2*(sizeof(sub_elems)/sizeof(helem_t))+1)


enum {
    ORD_UNDEFINED,    
    ORD_IDENTITY,
    ORD_P_IDENTITY,
    ORD_N_IDENTITY,
    ORD_E_IDENTITY,
    ORD_RANDOM,
    ORD_P_RANDOM,
    ORD_N_RANDOM,
    ORD_E_RANDOM,
    ORD_DEGREE,
    ORD_P_DEGREE,
    ORD_N_DEGREE,
    ORD_E_DEGREE,
    ORD_RANK,
    ORD_P_RANK,
    ORD_N_RANK,
    ORD_E_RANK,
    ORD_LAST
};

helem_t ord_elems[] =
{
    HELEM(ATOM(undefined), ORD_UNDEFINED),
    HELEM(ATOM(identity), ORD_IDENTITY),
    HELEM(ATOM(p_identity), ORD_P_IDENTITY),
    HELEM(ATOM(n_identity), ORD_N_IDENTITY),
    HELEM(ATOM(e_identity), ORD_E_IDENTITY),
    HELEM(ATOM(random), ORD_RANDOM),
    HELEM(ATOM(p_random), ORD_P_RANDOM),
    HELEM(ATOM(n_random), ORD_N_RANDOM),
    HELEM(ATOM(e_random), ORD_E_RANDOM),
    HELEM(ATOM(degree), ORD_DEGREE),
    HELEM(ATOM(p_degree), ORD_P_DEGREE),
    HELEM(ATOM(n_degree), ORD_N_DEGREE),
    HELEM(ATOM(e_degree), ORD_E_DEGREE),
    HELEM(ATOM(rank), ORD_RANK),
    HELEM(ATOM(p_rank), ORD_P_RANK),
    HELEM(ATOM(n_rank), ORD_N_RANK),
    HELEM(ATOM(e_rank), ORD_E_RANK),
    { .next = NULL, .atm_ptr = NULL, .enm = 0, .hval = 0}
};

#define ORD_HASH_SIZE (2*(sizeof(ord_elems)/sizeof(helem_t))+1)

typedef struct {
    helem_t* opt_hash[OPT_HASH_SIZE];
    helem_t* stat_hash[STAT_HASH_SIZE];
    helem_t* varinfo_hash[VARINFO_HASH_SIZE];
    helem_t* litinfo_hash[LITINFO_HASH_SIZE];
    helem_t* clinfo_hash[CLINFO_HASH_SIZE];
    helem_t* sub_hash[SUB_HASH_SIZE];
    helem_t* ord_hash[ORD_HASH_SIZE];
} nif_ctx_t;


static heap_t* new_heap_block(size_t size)
{
    heap_t* hp;
    if ((hp = VARP_ALLOC(size + HEAP_ALIGN - 1)) == NULL)
	return NULL;
    hp->current = hp->base + PAD(hp->base,HEAP_ALIGN);
    hp->end     = hp->current + (size - sizeof(heap_t));
    return hp;
}

static void* heap_alloc(slist_t* list, size_t obj_size)
{
    heap_t* hp;
    void* ptr;

    if (obj_size > (HEAP_BLOCK_SIZE - sizeof(heap_t)))
	return NULL;
    if (slist_is_empty(list))
	hp = slist_insert_first(list, new_heap_block(HEAP_BLOCK_SIZE));
    else {
	hp = slist_first(list);
	if (hp->current + obj_size >= hp->end)
	    hp = slist_insert_first(list, new_heap_block(HEAP_BLOCK_SIZE));
    }
    ptr = hp->current;
    hp->current += obj_size;
    return ptr;
}

static void heap_cleanup(slist_t* list)
{
    heap_t* hp = slist_first(list);
    while (hp != NULL) {
	heap_t* hp_next = slist_next(hp);
	VARP_FREE(hp);
	hp = hp_next;
    }
}

static int allocator_init(allocator_t* ap, size_t size)
{
    ap->size = ALIGN(size, HEAP_ALIGN);
    slist_init(&ap->heap_list);
    slist_init(&ap->free_list);
    return 0;
}

static void allocator_cleanup(allocator_t* ap)
{
    heap_cleanup(&ap->heap_list);
    slist_init(&ap->heap_list);
    slist_init(&ap->free_list);
}

static void* obj_alloc(allocator_t* ap)
{
    if (slist_is_empty(&ap->free_list))
	return heap_alloc(&ap->heap_list, ap->size);
    return slist_take_first(&ap->free_list);
}

static void obj_free(allocator_t* ap, void* ptr)
{
    slist_insert_last(&ap->free_list, ptr);
}

// make sure there are at least n "free" objects to
// allocate from
static int obj_pre_alloc(allocator_t* ap, size_t n)
{
    heap_t* hp;    
    size_t m;
    size_t size;
    int i;
    
    // check number of elements are on free list
    m = slist_length(&ap->free_list);
    if (m >= n) return 0;
    n -= m;

    // check number of elements that can be allocated from current heap
    if ((hp = slist_first(&ap->heap_list)) != NULL) {
	size_t r = (hp->end - hp->current) / ap->size;
	for (i = 0; i < (int)r; i++) {
	    void* obj = heap_alloc(&ap->heap_list, ap->size);
	    obj_free(ap, obj);
	}
	n -= r;
    }

    // now create big segement for rest of the objects
    size = n * ap->size;
    if (size < HEAP_BLOCK_SIZE)
	size = HEAP_BLOCK_SIZE;
    if ((hp = new_heap_block(size)) == NULL)
	return -1;
    // printf("add heap block size = %ld\n", size);
    slist_insert_first(&ap->heap_list, hp);
    return (int) n;
}


static void arc4_init(arc4_stream_t *as)
{
    int n;

    for (n = 0; n < 256; n++)
	as->s[n] = n;
    as->i = 0;
    as->j = 0;
}

static void arc4_add_random(arc4_stream_t* as, uint8_t* dat, int datlen)
{
    int     n;
    uint8_t si;

    as->i--;
    for (n = 0; n < 256; n++) {
	as->i = (as->i + 1);
	si = as->s[as->i];
	as->j = (as->j + si + dat[n % datlen]);
	as->s[as->i] = as->s[as->j];
	as->s[as->j] = si;
    }
}

static inline uint8_t arc4_getbyte(arc4_stream_t* as)
{
    uint8_t si, sj;

    as->i = (as->i + 1);
    si = as->s[as->i];
    as->j = (as->j + si);
    sj = as->s[as->j];
    as->s[as->i] = sj;
    as->s[as->j] = si;
    return as->s[(si + sj) & 0xff];
}

static uint32_t arc4_random(arc4_stream_t* as)
{
    uint32_t val;

    val = arc4_getbyte(as) << 24;
    val |= arc4_getbyte(as) << 16;
    val |= arc4_getbyte(as) << 8;
    val |= arc4_getbyte(as);
    return val;
}

static void arc4_stir(arc4_stream_t* as)
{
    int i;
    struct {
	time_t t;
	uint8_t rnd[128 - sizeof(time_t)];
    } rdat;

    memset(&rdat, 0, sizeof(rdat));

    rdat.t = time(0);

#if defined(__WIN32__) || defined(_WIN32)
    for (i = 0; i < (int) sizeof(rdat.rnd); i++)
	rdat.rnd[i] = i;
#else
    {
	FILE* f;
	if ((f = fopen(RANDOMDEV, "r")) != NULL) {
	    int r = fread(rdat.rnd, 1, sizeof(rdat.rnd), f);
	    (void) r;
	    fclose(f);
	}
    }
#endif
    arc4_add_random(as, (void *) &rdat, sizeof(rdat));
    for (i = 0; i < 1024; i++)
	arc4_getbyte(as);
}

static uint32_t arc4_random_uniform(arc4_stream_t* as, uint32_t upper_bound)
{
    uint32_t r, min;

    if (upper_bound < 2)
	return 0;
    if (upper_bound > 0x80000000)
	min = 1 + ~upper_bound;	// 2**32 - upper_bound
    else
	// (2**32 - (x * 2)) % x == 2**32 % x when x <= 2**31
	min = ((0xffffffff - (upper_bound * 2)) + 1) % upper_bound;
    while(1) {
	r = arc4_random(as);
	if (r >= min)
	    break;
    }
    return r % upper_bound;
}

static void varp_set_seed(varp_t* vp, uint64_t seed)
{
    vp->opt.seed = seed;
    if (!seed)
	arc4_stir(&vp->as);
    else {
	arc4_init(&vp->as);
	arc4_add_random(&vp->as, (uint8_t*)&seed, sizeof(seed));
    }
}

// get a key (atom or an existing atom from string)
static int get_key(ErlNifEnv* env, ERL_NIF_TERM arg, ERL_NIF_TERM* keyp)
{
    if (enif_is_atom(env, arg)) {
	*keyp = arg;
	return 1;
    }
    else {
	char buf[256];
	if (enif_get_string(env,arg,buf,sizeof(buf),ERL_NIF_LATIN1) <= 0)
	    return 0;
	if (!enif_make_existing_atom(env,buf,keyp,ERL_NIF_LATIN1))
	    return 0;
	return 1;
    }
}
    
static int equal_string(ErlNifEnv* env, ERL_NIF_TERM atm, ERL_NIF_TERM arg)
{
    char buf[256];
    ERL_NIF_TERM xatm;
    // fixme: hash all atoms at load time
    if (enif_get_string(env, arg, buf, sizeof(buf), ERL_NIF_LATIN1) <= 0)
	return 0;
    if (!enif_make_existing_atom(env, buf, &xatm, ERL_NIF_LATIN1))
	return 0;
    return (atm == xatm);
}

// return 2^r when 2^r > size
static size_t next_pow2(size_t size)
{
    bool_t is_pow2 = (size>0) && ((size & (size-1)) == 0);
    size_t next_size;

    next_size = is_pow2 ? size : 1;
    while(next_size <= size)
	next_size *= 2;
    return next_size;
}

static dynarray_t* dynarray_create(varp_t* vp, size_t capacity, size_t width)
{
    dynarray_t* dp;

    if ((dp = obj_alloc(&vp->dyn_allocator)) != NULL) {
	if (dynarray_init(dp, capacity, width) < 0) {
	    obj_free(&vp->dyn_allocator, dp);
	    return NULL;
	}
    }
    return dp;
}

static dynarray_t* dynarray_empty(varp_t* vp, size_t width)
{
    return dynarray_create(vp, 0, width);
}

static void dynarray_destroy(varp_t* vp, dynarray_t* dp)
{
    if (dp) {
	dynarray_clear(dp);
	obj_free(&vp->dyn_allocator, dp);
    }
}

//
// li is converted into a unsigned representation of
// li < 0 :  2*-li + 1
// li >=0 :  2*li
//
// then li is written as b0...bl
//
#define EXT  0x80
#define MASK  0x7f

#if defined(__WIN32__) || defined(_WIN32)
static int CLZ(int x)
{
    int count = sizeof(x)*8;
    while(x) {
	x >>= 1;
	count--;
    }
    return count;
}
#else
#define CLZ(x)      __builtin_clz((x))
#endif

static int compress_int(int li, uint8_t* ptr)
{
    int len;
    uint8_t* ptr0 = ptr;

    li = (li < 0) ? ((-li)<<1)+1 : li << 1;
    len = sizeof(int)*8 - CLZ(li);
    while(len > 7) {
	*ptr++ = (li & MASK) + EXT;
	li >>= 7;
	len -= 7;
    }
    *ptr++ = (li & MASK);
    return (int)(ptr-ptr0);
}

#if 0
static int decompress_int(uint8_t* ptr)
{
    int li = 0;
    int i = 0;
    uint8_t code;

    do {
	code = *ptr++;
	li |= ((code & MASK) << i);
	i += 7;
    } while(code & EXT);

    if (li & 1)
	return -(li>>1);
    return
	li >> 1;
}
#endif



static inline clause_t* get_clause(varp_t* vp, cix_t index)
{
    if (IS_PB_CIX(index))
	return NULL;
    return vp->clauseset[GET_SI(index)][GET_IX(index)];
}

static inline void set_clause(varp_t* vp, cix_t index, clause_t* cp)
{
#ifdef DEBUG
    if (cp == NULL)
	enif_fprintf(stdout, "set_clause %d[%d] = NULL\r\n",
		    GET_SI(index),GET_IX(index));
    else
	print_clause(vp, "set_clause", cp);
#endif
    vp->clauseset[GET_SI(index)][GET_IX(index)] = cp;
}

static size_t get_number_of_clauses(varp_t* vp)
{
    size_t cnum = 0;
    int si;
    for (si = 0; si < NUM_CSET; si++)
	cnum += vp->cnum[si];
    return cnum;
}

static inline literal_t* vindex_ll(varp_t* vp, int i)
{
    ASSERT(i != 0);
    return &vp->var_map[ABS(i)]->lit[(i<0)];
}

static inline lit_t vindex_l(varp_t* vp, int i)
{
    UNUSED(vp);
    return (lit_t) IMPORT(i);
}

static inline int is_neg_l(lit_t l)
{
    return L_SIGN(l);
}

static inline int is_constant_l(varp_t* vp, lit_t l)
{
    UNUSED(vp);
    return ((l == LIT_TRUE) || (l == LIT_FALSE));
}

static inline int export_l(lit_t l)
{
    return EXPORT(l);
}

static inline ERL_NIF_TERM external_l(ErlNifEnv* env,lit_t l)
{
    if (l == LIT_TRUE)
	return enif_make_boolean(env, true);
    else if (l == LIT_FALSE)
	return enif_make_boolean(env, false);
    else
	return enif_make_int(env, export_l(l));
}

static inline lit_t neg_l(lit_t l)
{
    return L_NEG(l);
}

static inline literal_t* l2ll(varp_t* vp, lit_t xl)
{
    return &vp->var_map[INDEX(xl)]->lit[L_SIGN(xl)];
}

// access variable from lit_t
static inline variable_t* var_l(varp_t* vp, lit_t l)
{
    return vp->var_map[INDEX(l)];
}

static inline ival_t get_vv(varp_t* vp, variable_t* var)
{
    return (ival_t) vp->lit_value[(var->ix)<<1];
}

static inline void clr_vv(varp_t* vp, variable_t* var)
{
    vp->lit_overlay[var->ix] = (I_UNDEF << 8) | I_UNDEF;    
}

static inline void bnd_vv(varp_t* vp, variable_t* var)
{
    vp->lit_overlay[var->ix] = (I_BOUND << 8) | I_BOUND;        
}

static inline void set_vv(varp_t* vp, variable_t* var, ival_t ivalue)
{
#if BYTE_ORDER == LITTLE_ENDIAN
    vp->lit_overlay[var->ix] = (I_NEG(ivalue)<<8) | ivalue;
#else
    vp->lit_overlay[var->ix] = (ivalue<<8) | I_NEG(ivalue);
#endif
}

static inline void clr_value(varp_t* vp, lit_t xp)
{
    vp->lit_overlay[INDEX(xp)] = (I_UNDEF << 8) | I_UNDEF;    
}

static inline void set_value(varp_t* vp, lit_t xp, ival_t ivalue)
{
#if BYTE_ORDER == LITTLE_ENDIAN
    vp->lit_overlay[INDEX(xp)] = (I_NEG(ivalue)<<8) | ivalue;
#else
    vp->lit_overlay[INDEX(xp)] = (ivalue<<8) | I_NEG(ivalue);
#endif
}

static inline void set_lev_phase(varp_t* vp, lit_t xp,
				 int level, cix_t cix, ival_t phase)
{
    varlev_t* vlp = &vp->var_lev[INDEX(xp)];
    vlp->level = level;
    vlp->implication_clause = cix;
    vlp->phase = phase;
    // after push_l: the literal is the last on its level
    vlp->tpos = vp->bnd[level].offs + vp->bnd[level].size - 1;
}

static inline void set_lev(varp_t* vp, lit_t xp, int level, cix_t cix)
{
    varlev_t* vlp = &vp->var_lev[INDEX(xp)];
    vlp->level = level;
    vlp->implication_clause = cix;
}

static inline ival_t get_value(varp_t* vp, lit_t l)
{
    return vp->lit_value[l];
}

static inline lit_t resolve_lit(varp_t* vp, lit_t xl)
{
    lit_t yl;
    while ((yl = vp->var_map[INDEX(xl)]->bl) != LIT_NONE)
	xl = is_neg_l(xl) ? L_NEG(yl) : yl;
    return xl;
}

static inline int phase_export(varp_t* vp, variable_t* var)
{
    return (vp->var_lev[var->ix].phase == I_FALSE) ? -var->ix : var->ix;
}

static inline ival_t decide_phase(varp_t* vp, lit_t xp)
{
    ival_t v;
    if (vp->opt.use_phase) { // use "saved" phase
	v = vp->var_lev[INDEX(xp)].phase;
    }
    else
	v = vp->opt.init_phase;
    if (v == I_UNDEF) {
	uint8_t asb = vp->asb;
	int shr = vp->phase_shift;
	if (shr >= 8) {
	    vp->asb = asb = arc4_getbyte(&vp->as);
	    shr = 0;
	}
	v = ((asb >> shr) & 1) ? I_TRUE : I_FALSE;
	vp->phase_shift = shr+1;
    }
    return v;
}

static inline int variable_is_bound(varp_t* vp, variable_t* var)
{
    return get_vv(vp, var) != I_UNDEF;
}

static inline int variable_is_unbound(varp_t* vp, variable_t* var)
{
    return get_vv(vp, var) == I_UNDEF;
}


// return the lit that the variable is bound to
static inline lit_t lit_vv(varp_t* vp, variable_t* var)
{
    ival_t ival = get_vv(vp, var);
    ASSERT(I_CONST(ival));
    return (ival == I_FALSE) ?
	vindex_l(vp, -var->ix) : vindex_l(vp, var->ix);
}

// return the lit that the variable is bound to
static inline lit_t lit_l(varp_t* vp, lit_t xl)
{
    lit_t  vl = L_VAR(xl);
    ival_t ival = get_value(vp, vl);
    ASSERT(I_CONST(ival));
    return (ival == I_FALSE) ? L_NEG(vl) : vl;
}

static inline int lit_markb(varp_t* vp, lit_t xl)
{
    return vp->lit_mark[xl];
}

// check that all markbits are set
static inline int is_marked(varp_t* vp, lit_t xl, markbits_t markbits)
{
    return (vp->lit_mark[xl] & markbits) == markbits;
}

static inline void set_marks(varp_t* vp, lit_t xl, markbits_t markbits)
{
    vp->lit_mark[xl] |= markbits;
}

static inline void clr_marks(varp_t* vp, lit_t xl, markbits_t markbits)
{
    vp->lit_mark[xl] &= ~markbits;
}

// return 1 if marked 0 otherwise
static inline int lit_mark_if_unmarked(varp_t* vp, lit_t xl, markbits_t markbit)
{
    if (!(vp->lit_mark[xl] & markbit)) {
	vp->lit_mark[xl] |= markbit;
	return 1;
    }
    return 0;
}

static inline void add_mark(varp_t* vp, lit_t xl, markbits_t markbits)
{
    lit_t vl = L_VAR(xl);
    if (!is_marked(vp, vl, VAR_MARKL)) {
	dynvar_append(vp->mark_stack, &vl);
	set_marks(vp, vl, VAR_MARKL);
    }
    set_marks(vp, vl, markbits);    
}


static inline void mark0_lit(varp_t* vp, lit_t xl)
{
    lit_t vl = L_VAR(xl);
    if (!is_marked(vp, vl, VAR_MARK0)) {
	add_mark(vp, vl, VAR_MARK0);
	if (is_neg_l(xl))
	    set_marks(vp, vl, VAR_MARKN);
    }
}

// set mark1 when mark0 is set and correct sign is set
static inline void add_mark1_lit(varp_t* vp, lit_t xl)
{
    lit_t vl = L_VAR(xl);
    if (is_marked(vp, vl, VAR_MARK0)) { // must be marked
	int neg = is_marked(vp, vl, VAR_MARKN);
	if (is_neg_l(xl) == neg)
	    set_marks(vp, vl, VAR_MARK1);
    }
}

static inline void unmark_var(varp_t* vp, variable_t* var)
{
    lit_t xl = MAKE_LIT(var->ix, 0);
    clr_marks(vp, xl, VAR_MARKL|VAR_MARK0|VAR_MARK1|VAR_MARKN);
}

// return true iff variable is marked as used or
// variable does occur in some clause
static inline int variable_is_used(varp_t* vp, variable_t* var)
{
    lit_t xl = MAKE_LIT(var->ix, 0);
    return vp->opt.all_used || is_marked(vp, xl, VAR_USED);
}

static inline int variable_is_unused(varp_t* vp, variable_t* var)
{
    return !variable_is_used(vp, var);
}

// ---------------------------------------------------------------------
// Activity heap (opt.decay > 0): VSIDS with decay, MiniSat style.
// The order list is kept as the initial order and tie break (rank).
// ---------------------------------------------------------------------

static inline int heap_before(varp_t* vp, uint32_t a, uint32_t b)
{
    variable_t* va = vp->var_map[a];
    variable_t* vb = vp->var_map[b];
    if (va->act != vb->act) return va->act > vb->act;
    return va->rank < vb->rank;
}

static void heap_up(varp_t* vp, int i)
{
    uint32_t x = vp->heap[i];
    while (i > 0) {
	int p = (i-1)/2;
	if (!heap_before(vp, x, vp->heap[p])) break;
	vp->heap[i] = vp->heap[p];
	vp->var_map[vp->heap[i]]->hpos = i;
	i = p;
    }
    vp->heap[i] = x;
    vp->var_map[x]->hpos = i;
}

static void heap_down(varp_t* vp, int i)
{
    int n = (int) dynvar_size(vp->heap);
    uint32_t x = vp->heap[i];
    while (1) {
	int l = 2*i+1, r = l+1, c;
	if (l >= n) break;
	c = (r < n && heap_before(vp, vp->heap[r], vp->heap[l])) ? r : l;
	if (!heap_before(vp, vp->heap[c], x)) break;
	vp->heap[i] = vp->heap[c];
	vp->var_map[vp->heap[i]]->hpos = i;
	i = c;
    }
    vp->heap[i] = x;
    vp->var_map[x]->hpos = i;
}

static void heap_insert(varp_t* vp, variable_t* var)
{
    uint32_t ix = var->ix;
    if (var->hpos >= 0) return;
    if (dynvar_append(vp->heap, &ix) < 0) return;
    heap_up(vp, (int) dynvar_size(vp->heap) - 1);
}

// remove the top, return its variable index (0 when empty)
static uint32_t heap_remove_top(varp_t* vp)
{
    int n = (int) dynvar_size(vp->heap);
    uint32_t x;
    if (n == 0) return 0;
    x = vp->heap[0];
    vp->var_map[x]->hpos = -1;
    n--;
    if (n > 0) {
	vp->heap[0] = vp->heap[n];
	dynvar_resize(vp->heap, n);
	heap_down(vp, 0);
    }
    else
	dynvar_resize(vp->heap, 0);
    return x;
}

// rebuild from the order list: ranks follow the list, every unbound
// used variable goes into the heap
static void order_heap_rebuild(varp_t* vp)
{
    variable_t* var;
    uint32_t rank = 0;
    int n = (int) dynvar_size(vp->var_map);
    int i;
    for (i = 0; i < n; i++)
	if (vp->var_map[i]) vp->var_map[i]->hpos = -1;
    dynvar_resize(vp->heap, 0);
    for (var = cdlist_first(&vp->order_list); var != NULL;
	 var = cdlist_next(var)) {
	var->rank = rank++;
	if (!variable_is_bound(vp, var) && variable_is_used(vp, var))
	    heap_insert(vp, var);
    }
    vp->heap_dirty = 0;
}

static void heap_reset_activity(varp_t* vp)
{
    int n = (int) dynvar_size(vp->var_map);
    int i;
    for (i = 0; i < n; i++)
	if (vp->var_map[i]) vp->var_map[i]->act = 0.0;
    vp->var_inc = 1.0;
}

static void heap_bump(varp_t* vp, variable_t* var)
{
    var->act += vp->var_inc;
    if (var->act > 1e100) {
	int n = (int) dynvar_size(vp->var_map);
	int i;
	for (i = 0; i < n; i++)
	    if (vp->var_map[i]) vp->var_map[i]->act *= 1e-100;
	vp->var_inc *= 1e-100;
    }
    if (var->hpos >= 0)
	heap_up(vp, var->hpos);
}

// next decision variable in decay mode: the most active unbound one
static uint32_t heap_decide_var(varp_t* vp)
{
    if (vp->heap_dirty)
	order_heap_rebuild(vp);
    while (dynvar_size(vp->heap) > 0) {
	uint32_t x = vp->heap[0];
	variable_t* var = vp->var_map[x];
	if (!variable_is_bound(vp, var) && variable_is_used(vp, var))
	    return x;
	heap_remove_top(vp);
    }
    return 0;
}

static inline int lit_is_atom(varp_t* vp, lit_t xl)
{
    return is_marked(vp, L_VAR(xl), VAR_ATOM);
}

// clear before use!  clear all marks and clear mark list
static void unmark_all(varp_t* vp)
{
    size_t nmarked = dynvar_size(vp->mark_stack);
    int i;

    for (i = 0; i < (int)nmarked; i++) {
	lit_t vl = vp->mark_stack[i];
	clr_marks(vp, vl, VAR_MARKL|VAR_MARK0|VAR_MARK1|VAR_MARKN);
    }
    dynvar_resize(vp->mark_stack, 0);
}

static void clear_conflict_marks(varp_t* vp,cix_t* cixv, size_t len)
{
    while(len--) {
	cix_t cix = *cixv++;
	if (IS_PB_CIX(cix)) {
	    uint32_t rix = PB_RIX(cix);
	    if ((rix < dynvar_size(vp->rules)) && (vp->rules[rix] != NULL))
		vp->rules[rix]->conflict = 0;
	}
	else {
	    clause_t* cp = get_clause(vp, cix);
	    if (cp != NULL)
		cp->conflict = 0;
	}
    }
}

#define DJB_HASH_INIT 5381

static uint32_t djb_ihash_update(uint32_t h, uint8_t* ptr, size_t len)
{
    while(len--) {
	uint8_t c = *ptr++;
	h = ((h << 5) + h) + toupper(c);
    }
    return h;
}

static uint32_t djb_hash_update(uint32_t h, uint8_t* ptr, size_t len)
{
    while(len--)
	h = ((h << 5) + h) + (*ptr++);
    return h;
}

static uint32_t djb_hash(uint8_t* ptr, size_t len)
{
    return djb_hash_update(DJB_HASH_INIT, ptr, len);
}

static uint32_t djb_ihash(uint8_t* ptr, size_t len)
{
    return djb_ihash_update(DJB_HASH_INIT, ptr, len);
}


// Hash function is : length(L) + [SUM i] Li^2  (mod 2^32)

static inline uint32_t literal_hash_add(uint32_t hvalue, lit_t l)
{
    int32_t li = export_l(l);
    return hvalue + 1 + li*li;
}

static inline uint32_t literal_hash_del(uint32_t hvalue, lit_t l)
{
    int32_t li = export_l(l);
    return hvalue - 1 - li*li;
}

static uint32_t literal_array_hash(varp_t* vp, lit_t* lit, size_t size)
{
    UNUSED(vp);
    uint32_t hvalue = 0;

    while(size--) {
	lit_t l = *lit++;
	ASSERT(l != LIT_TRUE);
	if (l == LIT_FALSE)  // count as zero
	    continue;
	hvalue = literal_hash_add(hvalue, l);
    }
    return hvalue;
}

// circular array of format buffers
#define MAX_FORMAT_BUFFERS 16
#define MAX_FORMAT_BUFFER_SIZE 256
static int format_index = 0;
static char fbuffer0[MAX_FORMAT_BUFFER_SIZE];
static char fbuffer1[MAX_FORMAT_BUFFER_SIZE];
static char fbuffer2[MAX_FORMAT_BUFFER_SIZE];
static char fbuffer3[MAX_FORMAT_BUFFER_SIZE];
static char fbuffer4[MAX_FORMAT_BUFFER_SIZE];
static char fbuffer5[MAX_FORMAT_BUFFER_SIZE];
static char fbuffer6[MAX_FORMAT_BUFFER_SIZE];
static char fbuffer7[MAX_FORMAT_BUFFER_SIZE];
static char fbuffer8[MAX_FORMAT_BUFFER_SIZE];
static char fbuffer9[MAX_FORMAT_BUFFER_SIZE];
static char fbufferA[MAX_FORMAT_BUFFER_SIZE];
static char fbufferB[MAX_FORMAT_BUFFER_SIZE];
static char fbufferC[MAX_FORMAT_BUFFER_SIZE];
static char fbufferD[MAX_FORMAT_BUFFER_SIZE];
static char fbufferE[MAX_FORMAT_BUFFER_SIZE];
static char fbufferF[MAX_FORMAT_BUFFER_SIZE];

static char* format_buffer[MAX_FORMAT_BUFFERS] =
{
    fbuffer0, fbuffer1, fbuffer2, fbuffer3,
    fbuffer4, fbuffer5, fbuffer6, fbuffer7,
    fbuffer8, fbuffer9, fbufferA, fbufferB,
    fbufferC, fbufferD, fbufferE, fbufferF
};

static char* get_format_buffer()
{
    char* buffer = format_buffer[format_index];
    format_index = (format_index + 1) % MAX_FORMAT_BUFFERS;
    return buffer;
}

// FIXME : format index term?
static char* symbol_strname(symbol_t* sp)
{
    char* buf = get_format_buffer();
    strcpy(buf, (char*) sp->name);
    return buf;
}

// format the name of the first symbol alias
static char* literal_strname(literal_t* lp)
{
    sref_t* sr = dynarray_element(lp->sref, 0);
    if (sr != NULL) {
	char* symname = symbol_strname(sr->sp);
	if (sr->sp->is_scalar)
	    return symname;
	else {
	    char* buf = get_format_buffer();
	    snprintf(buf, MAX_FORMAT_BUFFER_SIZE, "%s[%d]", symname, sr->pos);
	    return buf;
	}
    }
    else
	return "";
}

// format the name of the first symbol alias
static char* variable_strname(variable_t* var)
{
    return literal_strname(&var->lit[LIT_POS]);
}

// FIXME make thread safe
static char* format_variable(variable_t* var)
{
    char* buf = get_format_buffer();
    if (dynarray_element(var->lit[LIT_POS].sref, 0) != NULL)
	snprintf(buf, MAX_FORMAT_BUFFER_SIZE, "%s", variable_strname(var));
    else
	snprintf(buf, MAX_FORMAT_BUFFER_SIZE, "%d", var->ix);
    return buf;
}

// FIXME make thread safe
static char* format_lit(varp_t* vp, lit_t xl)
{
    char* buf = get_format_buffer();    
    literal_t* lp;    
    char* sign = "";

    if (xl == LIT_TRUE) return "t";
    if (xl == LIT_FALSE) return "f";

    if (is_neg_l(xl)) {
	sign = "!";
	xl = neg_l(xl);
    }
    lp = l2ll(vp, xl);
    if (dynarray_element(lp->sref, 0) != NULL)
	snprintf(buf,MAX_FORMAT_BUFFER_SIZE,"%s%s", sign, literal_strname(lp));
    else
	snprintf(buf,MAX_FORMAT_BUFFER_SIZE,"%s$%d", sign, INDEX(xl));
    return buf;  
}

static char* indent(int level)
{
    char* buf = get_format_buffer();
    int n = MIN(128-1, 2*level);
    memset(buf, ' ', 2*n);
    buf[n] = '\0';
    return buf;
}

static char* format_ival(ival_t v)
{
    switch(v) {
    case I_UNDEF: return "u";
    case I_FALSE: return "f";
    case I_TRUE:  return "t";
    case I_BOUND:  return "b";
    default: return "?";
    }
}

void print_lit(lit_t l)
{
    if (l == LIT_TRUE)
	enif_fprintf(stdout, "t");
    else if (l == LIT_FALSE)
	enif_fprintf(stdout, "f");
    else if (L_SIGN(l))
	enif_fprintf(stdout, "-%d", INDEX(l));
    else
	enif_fprintf(stdout, "%d", INDEX(l));
}

void print_lit_array(char* label, lit_t* lit, size_t size)
{
    if (size == 0)
	enif_fprintf(stdout, "%s=[]", label);
    else {
	unsigned k;
	enif_fprintf(stdout, "%s=[", label);
	print_lit(lit[0]);
	for (k=1; k<size; k++) {
	    enif_fprintf(stdout, ",");
	    print_lit(lit[k]);
	}
	enif_fprintf(stdout, "]\r\n");
    }
}

void print_sym_array(varp_t* vp, lit_t* lit, size_t size)
{
    if (size == 0)
	enif_fprintf(stdout, "[]");
    else {
	unsigned k;
	enif_fprintf(stdout, "[");
	enif_fprintf(stdout, "%s", format_lit(vp, lit[0]));
	for (k=1; k<size; k++)
	    enif_fprintf(stdout, ",%s", format_lit(vp, lit[k]));
	enif_fprintf(stdout, "]");
    }
}

void print_sym_array_nl(varp_t* vp, lit_t* lit, size_t size)
{
    print_sym_array(vp, lit,size);
    enif_fprintf(stdout, "\r\n");
}

void print_clause(varp_t* vp, char* label, clause_t* cp)
{
    unsigned k;
    enif_fprintf(stdout, "%s %d:%d (t=%ld) [%d/%s",
		 label, GET_SI(cp->cix), GET_IX(cp->cix),
		 cp->stamp, export_l(cp->lit[0]),
		 format_ival(get_value(vp,cp->lit[0])));
    for (k=1; k<cp->size; k++)
	enif_fprintf(stdout, ",%d/%s",
		     export_l(cp->lit[k]),
		     format_ival(get_value(vp,cp->lit[k])));
    enif_fprintf(stdout, "]\r\n");
}

void print_sym_clause(varp_t* vp, char* label, clause_t* cp)
{
    enif_fprintf(stdout, "%s id=%d:%d ",
		 label, GET_SI(cp->cix), GET_IX(cp->cix));
    print_sym_array(vp, cp->lit, cp->size);
    if (cp->dead)
	enif_fprintf(stdout, " dead");
    enif_fprintf(stdout, "\r\n");
}



// add clause cp to the watch vector of literal xl
static int watch_push(varp_t* vp, lit_t xl, clause_t* cp, lit_t blocker)
{
    literal_t* lp = l2ll(vp, xl);
    if (lp->nws == lp->cws) {
	uint32_t cap = lp->cws ? 2*lp->cws : 4;
	watch_t* ws = VARP_REALLOC(lp->ws, cap*sizeof(watch_t));
	if (ws == NULL) return -1;
	lp->ws = ws;
	lp->cws = cap;
    }
    lp->ws[lp->nws].cp = cp;
    lp->ws[lp->nws].blocker = blocker;
    lp->nws++;
    return 0;
}

// FIXME: make constant
// remove clause cp from the watch vector of literal xl (rare: level 0
// retirement and substitution), order is not significant
static void watch_remove(varp_t* vp, clause_t* cp, lit_t xl)
{
    literal_t* lp = l2ll(vp, xl);
    uint32_t i;
    for (i = 0; i < lp->nws; i++) {
	if (lp->ws[i].cp == cp) {
	    lp->ws[i] = lp->ws[lp->nws-1];
	    lp->nws--;
	    return;
	}
    }
}

// remove the 2-WL watch points
static void clause_unwatch(varp_t* vp, clause_t* cp)
{
    if (cp->watched) {
	watch_remove(vp, cp, cp->lit[0]);
	if (cp->size != 0)   // a monitor clause has one watch only
	    watch_remove(vp, cp, cp->lit[1]);
	cp->watched = 0;
    }
}

static void schedule_unwatch_clause(varp_t* vp, clause_t* cp)
{
    if (!cp->unwatch) {
	dynvar_append(vp->unwatch, &cp);
	cp->unwatch = 1;
    }
}

// Three propagation orders, --qtype:
//   fifo       the queue is the tail of the trail: bnd_map[qhead..top) is
//              assigned but not yet propagated, nothing is copied
//   lifo       a stack qs of literals made false, newest first
//   recursive  an implied literal is propagated at once, inside the walk
//              that found it (depth first), the stack takes over past
//              MAX_BCP_DEPTH
// The order is a search heuristic: it decides which conflict is found
// first and so what is learnt.  The structure below is the same for all.
static inline int trail_top(varp_t* vp)
{
    bindings_t* bp = &vp->bnd[vp->level];
    return bp->offs + bp->size;
}
static inline void qs_push(varp_t* vp, lit_t xl)
{
    vp->qs[vp->qn++] = xl;   // sized with the trail, a literal is pending at most once
}
// drop whatever is left to propagate (after a conflict)
static inline void lqueue_clear(varp_t* vp)
{
    vp->qhead = trail_top(vp);
    vp->qn = 0;
}
// is xl (a false literal) still waiting to be propagated?  debug only
static int lqueue_member(varp_t* vp, lit_t xl)
{
    int i;
    if (vp->opt.qtype == q_fifo) {
	int top = trail_top(vp);
	for (i = vp->qhead; i < top; i++)
	    if (neg_l(vp->bnd_map[i]) == xl) return i;
    }
    else {
	for (i = 0; i < vp->qn; i++)
	    if (vp->qs[i] == xl) return i;
    }
    return -1;
}

// since level size is not included in num_bound we
// must add number of bindings on current level
//
static inline size_t get_num_bound(varp_t* vp)
{
    bindings_t* bp = &vp->bnd[vp->level];
    return vp->num_bound + bp->size;
}

static inline void set_max_bound(varp_t* vp)
{
    size_t n = get_num_bound(vp);
    if (n > vp->max_bound)
	vp->max_bound = n;
}

static inline size_t get_and_reset_max_bound(varp_t* vp)
{
    size_t n = vp->max_bound;
    vp->max_bound = 0;
    return n;
}

static inline void set_max_level(varp_t* vp)
{
    if (vp->level > vp->max_level)
	vp->max_level = vp->level;
}

// Get max level reset and return
static inline int32_t get_and_reset_max_level(varp_t* vp)
{
    int32_t level = vp->max_level;
    vp->max_level = 0;
    return level;
}

static inline void set_min_level(varp_t* vp)
{
    if (vp->level < vp->min_level)
	vp->min_level = vp->level;
}

// Get min level reset and return
static inline int32_t get_and_reset_min_level(varp_t* vp)
{
    int32_t level = vp->min_level;
    vp->min_level = MAX_INT32;  // yes max!
    return level;
}

static ERL_NIF_TERM make_cix(ErlNifEnv* env,cix_t cix)
{
    if (cix == CLAUSE_NONE)
	return enif_make_int(env, -1);
    else
	return enif_make_ulong(env, cix);
}

static int get_num_subscribers(varp_t* vp)
{
    return dlist_length(&vp->subs);
}

//
// send message to process(es) interested in permanent assignments
// of variables.
// send either
//     X      for permanent assignment
//     {X, Y} for substitution where Y is replaced by X
//

static int make_sub_info(varp_t* vp,uint32_t flags,ERL_NIF_TERM* info)
{
    ErlNifEnv* env = vp->msg_env;
    ERL_NIF_TERM sub_info_keys[12] = {
	ATOM(number_of_variables),
	ATOM(number_of_bound_variables),
	ATOM(number_of_clauses),
	ATOM(number_of_dead_clauses),
	ATOM(max_level),
	ATOM(max_bound),
	ATOM(number_of_subst_variables),
	ATOM(min_level),
	ATOM(number_of_conflicts),
	ATOM(number_of_propagations),
	ATOM(number_of_decisions),
	ATOM(number_of_bcps),
    };
    ERL_NIF_TERM values[12] = {
	ATOM(undefined),
	ATOM(undefined),
	ATOM(undefined),
	ATOM(undefined),
	ATOM(undefined),
	ATOM(undefined),
	ATOM(undefined),
	ATOM(undefined),
	ATOM(undefined),
	ATOM(undefined),
	ATOM(undefined),
	ATOM(undefined),
    };

    if (flags & SUB_FLAG_NUM_VARS)
	values[0] = enif_make_int(env, dynvar_size(vp->var_map)-1);
    if (flags & SUB_FLAG_NUM_BOUND)
	values[1] = enif_make_int(env, get_num_bound(vp));
    if (flags & SUB_FLAG_NUM_CLAUSES)
	values[2] = enif_make_int(env, get_number_of_clauses(vp));
    if (flags & SUB_FLAG_NUM_DEAD) {
	int n = vp->cdead[DELTA]+vp->cdead[GAMMA]+
	    vp->cdead[BETA]+vp->cdead[ALPHA];
	values[3] = enif_make_int(env, n);
    }
    if (flags & SUB_FLAG_MAX_LEVEL) {
	int val = get_and_reset_max_level(vp);
	values[4] = enif_make_int(env, val);
    }
    if (flags & SUB_FLAG_MAX_BOUND) {
	size_t val = get_and_reset_max_bound(vp);
	values[5] = enif_make_int(env, val);
    }
    if (flags & SUB_FLAG_NUM_SUBST)
	values[6] = enif_make_int(env, vp->num_subst);
    if (flags & SUB_FLAG_MIN_LEVEL) {
	int32_t val = get_and_reset_min_level(vp);
	if (val == MAX_INT32)
	    values[7] = ATOM(undefined);
	else
	    values[7] = enif_make_int(env, val);
    }
    if (flags & SUB_FLAG_NUM_CONFL)
	values[8] = enif_make_uint64(env, vp->counter[CONFLICT_COUNTER]);
    if (flags & SUB_FLAG_NUM_PROP)
	values[9] = enif_make_uint64(env, vp->counter[PROPAGATION_COUNTER]);
    if (flags & SUB_FLAG_NUM_DECI)
	values[10] = enif_make_uint64(env, vp->counter[DECISION_COUNTER]);
    if (flags & SUB_FLAG_NUM_BCP)
	values[11] = enif_make_uint64(env, vp->counter[BCP_COUNTER]);    
    return enif_make_map_from_arrays(env, sub_info_keys, values, 12, info);
}

static void log_permanent(varp_t* vp, lit_t xl, lit_t yl)
{
    ErlNifEnv* env = vp->msg_env;
    subscription_t* sp = dlist_first(&vp->subs);

    while (sp != NULL) {
	if ((sp->flags & SUB_FLAG_VAR) ||
	    ((sp->flags & SUB_FLAG_ATOM) && lit_is_atom(vp, xl))) {
	    ERL_NIF_TERM xt;
	    ERL_NIF_TERM yt;
	    ERL_NIF_TERM bnd = ATOM(false);
	    ERL_NIF_TERM info;
	    ERL_NIF_TERM msg;

	    if (yl == LIT_NONE) {
		xt = external_l(env,xl);
		bnd = xt;
	    }
	    else { // lit_is_atom(vp,yl)
		yt = external_l(env,yl);
		xt = external_l(env,xl);
		bnd = enif_make_tuple2(env, xt, yt);
	    }

	    if (make_sub_info(vp, sp->flags, &info)) {
		msg = enif_make_tuple3(env, ATOM(varp), bnd, info);
		if (vp->caller_env != NULL) {
		    enif_send(vp->caller_env, &sp->pid, env, msg);
		    enif_clear_env(env);
		}
		else {
		    DBG("caller_env NOT set!!!\r\n");
		}
	    }
	}
	sp = dlist_next(sp);
    }
}

static inline void print_top(varp_t* vp, char* where)
{
    if (vp->top == NULL)
	enif_fprintf(stdout, "%s: top = NULL\r\n", where);
    else 
	enif_fprintf(stdout, "%s: top = %d\r\n", where, vp->top->ix);
}

// this is called when undo'ing a variable
static inline void order_unbind(varp_t* vp, lit_t xl)
{
    clr_value(vp, xl);
    if (vp->opt.decay > 0.0 && !vp->heap_dirty)
	heap_insert(vp, var_l(vp, xl));

    if (vp->top == NULL)
	vp->top = var_l(vp, xl);
    else {
	variable_t* var = var_l(vp, xl);
	if (cdlist_is_before(var, vp->top))
	    vp->top = var;
    }
}

static inline void order_set_top(varp_t* vp, variable_t* var)
{
    if ((vp->top == NULL) || cdlist_is_before(var, vp->top)) {
	vp->top = var;
	// print_top(vp, "order_set_top");
    }
}

// move top if variable is unbound and used then check if variable
static inline void order_move_top(varp_t* vp, variable_t* var)
{
    if (variable_is_unbound(vp, var) && variable_is_used(vp, var)) {
	order_set_top(vp, var);
    }
}

// remove var from order list, update top if needed
static void order_remove(varp_t* vp, variable_t* var)
{
    if (var == vp->top) { // move top if var == top
	if (cdlist_is_last(&vp->order_list, var)) {
	    vp->top = cdlist_prev(var);
	    enif_fprintf(stdout, "set top = %d\r\n", vp->top->ix);
	}
	else {
	    vp->top = cdlist_next(var); // maybe NULL!
	    // print_top(vp, "order_remove");
	}
    }
    cdlist_remove(&vp->order_list, var);
}

static void order_insert_first(varp_t* vp, variable_t* var)
{
    cdlist_insert_first(&vp->order_list, var);
    order_move_top(vp, var);
}

static void order_insert_before(varp_t* vp,variable_t* anchor,variable_t* var)
{
    cdlist_insert_before(&vp->order_list, anchor, var);
    order_move_top(vp, var);
}

// insert var before top and move top if var is unbound
static inline void order_move_before_top(varp_t* vp, variable_t* var)
{
    if (vp->top == NULL) {
	order_remove(vp, var);
	order_insert_first(vp, var);
    }
    else if (var != vp->top) {
	order_remove(vp, var);
	order_insert_before(vp, vp->top, var);
    }
}

// set top when we lost track of it
static int setup_top(varp_t* vp)
{
    variable_t* var = cdlist_first(&vp->order_list);
    while((var != NULL) &&
	  (variable_is_bound(vp, var) || variable_is_unused(vp, var)))
	var = cdlist_next(var);
    vp->top = var;
    // print_top(vp, "setup_top");
    if (var != NULL)
	return var->ix;
    return 0;
}

// get next unbound variable from top, return variable index
static uint32_t next_unbound(varp_t* vp)
{
    variable_t* var;
    if ((var = vp->top) != NULL) {
	while((var != NULL) &&
	      (variable_is_bound(vp, var) || variable_is_unused(vp, var)))
	    var = cdlist_next(var);
	vp->top = var;
	if (var != NULL)
	    return var->ix;
    }
    return 0;
}

// the next decision variable: activity heap in decay mode, else the
// first unbound variable of the order list
static uint32_t decide_var(varp_t* vp)
{
    if (vp->opt.decay > 0.0)
	return heap_decide_var(vp);
    return next_unbound(vp);
}

// get unbound variable after var, return variable index
static uint32_t next_unbound_after(varp_t* vp, variable_t* var)
{
    if (cdlist_is_last(&vp->order_list, var))
	return 0;
    var = cdlist_next(var);
    while((var != NULL) &&
	  (variable_is_bound(vp, var) || variable_is_unused(vp, var)))
	var = cdlist_next(var);
    if (var != NULL)
	return var->ix;
    return 0;
}


// level=0 work
// after evaluation of a literal in the L literal queue
// schedule all clauses in cross referenced from !L to
// be killed.

static void kill_clauses(varp_t* vp, lit_t xl)
{
    literal_t* xp = l2ll(vp, xl);
    cix_t* xptr = dynarray_element(xp->xref, 0);
    size_t  len = dynarray_size(xp->xref);

    DBG_BCP("%sKill %s\r\n", indent(vp->level), format_lit(vp, xl));

    while(len--) {
	clause_t* cp = get_clause(vp, *xptr);
	if (cp && !cp->dead) { // not already dead
	    cp->dead = 1;
	    vp->cdead[GET_SI(cp->cix)]++;
	    schedule_unwatch_clause(vp, cp);
	}
	xptr++;
    }
}

static inline void push_l(varp_t* vp, lit_t xp, int level)
{
    bindings_t* bp;
    ASSERT(get_value(vp, xp) == I_UNDEF);
    bp = &vp->bnd[level];
    bindings(vp, bp)[bp->size++] = xp;
}

//
// Pseudo-Boolean rules: sum a_i*l_i >= c (pbrule_t, doc/PB.md)
//

static inline pbrule_t* get_rule(varp_t* vp, uint32_t rix)
{
    return (rix < dynvar_size(vp->rules)) ? vp->rules[rix] : NULL;
}

// the counters of an equality for a term of coefficient a made true
// or false (set), and back (unset)
static inline void pb_eq_set_true(pbrule_t* rp, uint64_t a)
{
    uint64_t m = a;
    rp->sum += a;
    rp->nundef--;
    while (m) {
	int j = __builtin_ctzll(m);
	m &= m - 1;
	rp->col[j].ntrue++;
	rp->col[j].nundef--;
    }
}

static inline void pb_eq_unset_true(pbrule_t* rp, uint64_t a)
{
    uint64_t m = a;
    rp->sum -= a;
    rp->nundef++;
    while (m) {
	int j = __builtin_ctzll(m);
	m &= m - 1;
	rp->col[j].ntrue--;
	rp->col[j].nundef++;
    }
}

static inline void pb_eq_set_false(pbrule_t* rp, uint64_t a)
{
    uint64_t m = a;
    rp->slack -= a;
    rp->nundef--;
    while (m) {
	int j = __builtin_ctzll(m);
	m &= m - 1;
	rp->col[j].nundef--;
    }
}

static inline void pb_eq_unset_false(pbrule_t* rp, uint64_t a)
{
    uint64_t m = a;
    rp->slack += a;
    rp->nundef++;
    while (m) {
	int j = __builtin_ctzll(m);
	m &= m - 1;
	rp->col[j].nundef++;
    }
}

// xl was made true: the rules whose sum has its negation lose it; an
// equality watching xl itself (PBW_TRUE) gains a true term
static inline void pb_assign(varp_t* vp, lit_t xl)
{
    literal_t* lp = l2ll(vp, neg_l(xl));
    uint32_t i;
    for (i = 0; i < lp->npws; i++) {
	pbrule_t* rp = lp->pws[i].rp;
	uint64_t a = lp->pws[i].a;
	if (!rp->eq)
	    rp->slack -= a;
	else if (a & PBW_TRUE) {
	    if (PBW_A(a)) pb_eq_set_true(rp, PBW_A(a));
	}
	else if (a)
	    pb_eq_set_false(rp, a);
    }
}

static inline void pb_unassign(varp_t* vp, lit_t xl)
{
    literal_t* lp = l2ll(vp, neg_l(xl));
    uint32_t i;
    for (i = 0; i < lp->npws; i++) {
	pbrule_t* rp = lp->pws[i].rp;
	uint64_t a = lp->pws[i].a;
	if (!rp->eq)
	    rp->slack += a;
	else if (a & PBW_TRUE) {
	    if (PBW_A(a)) pb_eq_unset_true(rp, PBW_A(a));
	}
	else if (a)
	    pb_eq_unset_false(rp, a);
    }
}

// the guard's value, a constant guard included
static inline ival_t pb_guard(varp_t* vp, pbrule_t* rp)
{
    if (rp->g == LIT_TRUE) return I_TRUE;
    if (rp->g == LIT_FALSE) return I_FALSE;
    return get_value(vp, rp->g);
}

static int pbwatch_push(varp_t* vp, lit_t xl, pbrule_t* rp, uint64_t a)
{
    literal_t* lp = l2ll(vp, xl);
    if (lp->npws == lp->cpws) {
	uint32_t cap = lp->cpws ? 2*lp->cpws : 4;
	pbwatch_t* ws = VARP_REALLOC(lp->pws, cap*sizeof(pbwatch_t));
	if (ws == NULL) return -1;
	lp->pws = ws;
	lp->cpws = cap;
    }
    lp->pws[lp->npws].rp = rp;
    lp->pws[lp->npws].a = a;
    lp->npws++;
    return 0;
}

static void pbwatch_remove(varp_t* vp, pbrule_t* rp, lit_t xl)
{
    literal_t* lp = l2ll(vp, xl);
    uint32_t i;
    for (i = 0; i < lp->npws; i++) {
	if (lp->pws[i].rp == rp) {
	    lp->pws[i] = lp->pws[lp->npws-1];
	    lp->npws--;
	    return;
	}
    }
}

// The reason a rule gives, into plit: for a conflict (forl ==
// LIT_NONE) its false literals; for forl, implied true by it, forl and
// the literals that were false when it was implied -- those before it
// on the trail, so one made false after it is not blamed.  As a
// clause every literal but forl is false, which is what the analysis
// expects of a reason.
//
// For an equality every decided term counts, true ones as their
// negation, and the guard as it is (the term forced by a sweep had
// the guard true, the last term kept off c had it false, the guard
// itself was forced by the terms); the variable explained is left out.
//
// The reason of an equality, into plit: the decided terms the
// deduction needs, true ones negated, with the guard as it was, and
// the literal explained first.  Which terms are needed is found by
// sweeping again over a subset: the terms decided before forl on the
// trail, less the columns whose decided terms can be left out with
// the deduction standing -- for `X == C` a mismatch is then the one
// bit, as the tree's gate would say, where every decided bit would
// be sound but long.  What the deduction was: the sum cannot be c (a
// conflict, or the guard made false), the sum is c (every term
// decided, the guard made true: all of them), a term pinned by the
// sweep down (the guard true), or the last term kept off c (the guard
// false: all the others).
static int pb_eq_reason(varp_t* vp, pbrule_t* rp, lit_t forl, uint32_t tpos)
{
    uint32_t n = rp->n, ncol = rp->ncol;
    uint32_t T[PB_MAX_COL], U[PB_MAX_COL];
    ival_t pin[PB_MAX_COL];
    uint8_t* use;                        // 1: a decided term in the reason
    uint32_t i, j, k;
    int forg = (forl != LIT_NONE) && (rp->g != LIT_TRUE) && (rp->g != LIT_FALSE)
	&& (L_VAR(forl) == L_VAR(rp->g));
    ival_t gv = pb_guard(vp, rp);
    int target;                          // 0: infeasible, 1: pinned column, 2: all
    uint32_t pcol = 0;
    ival_t pval = I_UNDEF;

    if ((use = VARP_ALLOC(n)) == NULL)
	return 0;
    for (i = 0; i < n; i++) {
	lit_t l = rp->t[i].l;
	ival_t v = get_value(vp, l);
	use[i] = (v != I_UNDEF) &&
	    !((forl != LIT_NONE) && (L_VAR(l) == L_VAR(forl))) &&
	    (vp->var_lev[INDEX(l)].tpos < tpos);
    }
    if (forl == LIT_NONE)                            // a conflict
	target = (gv == I_FALSE) ? 2 : 0;
    else if (forg)
	target = (get_value(vp, rp->g) == I_FALSE) ? 0 : 2;
    else if (gv == I_FALSE)
	target = 2;
    else
	target = 1;

    if (target != 2) {
	// the counts over the terms in use
	for (j = 0; j < ncol; j++) { T[j] = 0; U[j] = rp->col[j].cnt; }
	for (i = 0; i < n; i++) {
	    if (use[i] && (get_value(vp, rp->t[i].l) == I_TRUE)) {
		uint64_t m = rp->t[i].a;
		while (m) { j = __builtin_ctzll(m); m &= m - 1; T[j]++; U[j]--; }
	    }
	    else if (use[i]) {
		uint64_t m = rp->t[i].a;
		while (m) { j = __builtin_ctzll(m); m &= m - 1; U[j]--; }
	    }
	}
	if (target == 1) {
	    // the column that pinned forl to its value
	    ival_t fv = get_value(vp, forl);
	    uint64_t m = 0;
	    for (i = 0; i < n; i++)
		if (L_VAR(rp->t[i].l) == L_VAR(forl)) {
		    m = rp->t[i].a;
		    pval = (rp->t[i].l == forl) ? fv : ((fv == I_TRUE) ? I_FALSE : I_TRUE);
		    break;
		}
	    if (!pb_eq_sweep(rp, T, U, 1, pin))
		target = 2;                          // should not be; keep all
	    else {
		int found = 0;
		while (m) {
		    j = __builtin_ctzll(m); m &= m - 1;
		    if (pin[j] == pval) { pcol = j; found = 1; break; }
		}
		if (!found) target = 2;
	    }
	}
	else if (pb_eq_sweep(rp, T, U, 0, pin))
	    target = 2;                              // should not be; keep all
    }
    if (target != 2) {
	// leave out the columns that do not matter, one at a time
	for (j = 0; j < ncol; j++) {
	    uint32_t off = rp->col[j].off, cnt = rp->col[j].cnt;
	    uint32_t T2[PB_MAX_COL], U2[PB_MAX_COL];
	    int keep;
	    if ((target == 1) && (j == pcol)) continue;
	    memcpy(T2, T, ncol*sizeof(uint32_t));
	    memcpy(U2, U, ncol*sizeof(uint32_t));
	    for (k = off; k < off + cnt; k++) {
		i = rp->cterm[k];
		if (use[i]) {
		    uint64_t m = rp->t[i].a;
		    int tr = (get_value(vp, rp->t[i].l) == I_TRUE);
		    while (m) {
			uint32_t jj = __builtin_ctzll(m); m &= m - 1;
			if (tr) T2[jj]--;
			U2[jj]++;
		    }
		}
	    }
	    if (target == 0)
		keep = pb_eq_sweep(rp, T2, U2, 0, pin);   // feasible now: needed
	    else
		keep = !pb_eq_sweep(rp, T2, U2, 1, pin) || (pin[pcol] != pval);
	    if (!keep) {
		for (k = off; k < off + cnt; k++) use[rp->cterm[k]] = 0;
		memcpy(T, T2, ncol*sizeof(uint32_t));
		memcpy(U, U2, ncol*sizeof(uint32_t));
	    }
	}
    }
    dynvar_resize(vp->plit, 0);
    if (forl != LIT_NONE)
	dynvar_append(vp->plit, &forl);
    if ((rp->g != LIT_TRUE) && (rp->g != LIT_FALSE) && !forg) {
	if ((gv != I_UNDEF) && (vp->var_lev[INDEX(rp->g)].tpos < tpos)) {
	    lit_t gl = (gv == I_TRUE) ? neg_l(rp->g) : rp->g;
	    dynvar_append(vp->plit, &gl);
	}
    }
    for (i = 0; i < n; i++) {
	if (use[i]) {
	    lit_t l = rp->t[i].l;
	    if (get_value(vp, l) == I_TRUE) l = neg_l(l);
	    dynvar_append(vp->plit, &l);
	}
    }
    VARP_FREE(use);
    return (int) dynvar_size(vp->plit);
}

static int pb_reason(varp_t* vp, pbrule_t* rp, lit_t forl)
{
    uint32_t i;
    uint32_t tpos = (forl == LIT_NONE) ? 0xFFFFFFFF
	: vp->var_lev[INDEX(forl)].tpos;

    dynvar_resize(vp->plit, 0);
    if (forl != LIT_NONE)
	dynvar_append(vp->plit, &forl);
    if (rp->eq)
	return pb_eq_reason(vp, rp, forl, tpos);
    for (i = 0; i < rp->n; i++) {
	lit_t l = rp->t[i].l;
	if ((get_value(vp, l) == I_FALSE) &&
	    (vp->var_lev[INDEX(l)].tpos < tpos))
	    dynvar_append(vp->plit, &l);
    }
#ifdef PB_DEBUG
    {
	int flev = (forl == LIT_NONE) ? vp->level : vp->var_lev[INDEX(forl)].level;
	int fpos = -1, k;
	if (forl != LIT_NONE) {
	    lit_t* tv = bindings(vp, &vp->bnd[flev]);
	    for (k = 0; k < vp->bnd[flev].size; k++)
		if (L_VAR(tv[k]) == L_VAR(forl)) fpos = k;
	    if (fpos < 0)
		enif_fprintf(stderr, "pb_reason: forl %d not on its level %d trail (tpos %u offs %u)\r\n",
			     export_l(forl), flev, tpos, vp->bnd[flev].offs);
	}
	for (i = 1 - (forl == LIT_NONE); i < (int)dynvar_size(vp->plit); i++) {
	    lit_t l = vp->plit[i];
	    int lev = vp->var_lev[INDEX(l)].level;
	    int lpos = -1;
	    lit_t* tv = (lev >= 0) ? bindings(vp, &vp->bnd[lev]) : NULL;
	    if (lev >= 0)
		for (k = 0; k < vp->bnd[lev].size; k++)
		    if (L_VAR(tv[k]) == L_VAR(l)) lpos = k;
	    if ((lev > flev) || (lpos < 0) || ((forl != LIT_NONE) && (lev == flev) && (lpos >= fpos)))
		enif_fprintf(stderr, "pb_reason: bad literal %d level %d pos %d (tpos %u) for %d level %d pos %d (tpos %u), vp->level %d offs %u/%u\r\n",
			     export_l(l), lev, lpos, vp->var_lev[INDEX(l)].tpos,
			     (forl == LIT_NONE) ? 0 : export_l(forl), flev, fpos, tpos, vp->level,
			     (lev >= 0) ? vp->bnd[lev].offs : 0, vp->bnd[flev].offs);
	}
    }
#endif
    return (int) dynvar_size(vp->plit);
}

// The same as a clause of its own (pbtmp), for the code that walks
// reasons as clauses; release_reason frees it.
static clause_t* pb_reason_clause(varp_t* vp, pbrule_t* rp, lit_t forl)
{
    int n = pb_reason(vp, rp, forl);
    clause_t* cp;
    if ((cp = clause_dyn_alloc(vp, n)) == NULL)
	return NULL;
    cp->cix = MAKE_PB_CIX(rp->rix);
    cp->size = n;
    cp->lsize = n;
    cp->hvalue = 0;
    cp->dead = 0;
    cp->conflict = 0;
    cp->watched = 0;
    cp->unwatch = 0;
    cp->delete = 0;
    cp->mon = 0;
    cp->pbtmp = 1;
    cp->stamp = 0;
    memcpy(cp->lit, vp->plit, n*sizeof(lit_t));
    return cp;
}

// The clause behind a reason: the clause itself, or a rule's reason
// built for the occasion (forl the literal it implied, LIT_NONE for a
// conflict).  NULL for no clause.
static clause_t* reason_clause(varp_t* vp, cix_t cix, lit_t forl)
{
    if (IS_PB_CIX(cix)) {
	pbrule_t* rp = get_rule(vp, PB_RIX(cix));
	return (rp == NULL) ? NULL : pb_reason_clause(vp, rp, forl);
    }
    return get_clause(vp, cix);
}

static void release_reason(clause_t* cp)
{
    if ((cp != NULL) && cp->pbtmp) {
#if defined(__WIN32__) || defined(_WIN32)
	_aligned_free(cp);
#else
	free(cp);
#endif
    }
}

static inline void put_nq_l(varp_t* vp, lit_t xp, ival_t ivalue,
			    cix_t cix, int level)
{
    DBG_BCP("%sPut %s=%s @%d\r\n", indent(level), format_lit(vp,xp),
	    format_ival(ivalue), level);
    ASSERT(level >= 0);
    ASSERT(var_l(vp, xp)->bl == LIT_NONE);
    ASSERT(!I_CONST(get_value(vp, xp)));

    push_l(vp, xp ^ I_SIGN(ivalue), level);
    pb_assign(vp, xp ^ I_SIGN(ivalue));
    ivalue ^= L_SIGN(xp);
    set_value(vp, xp, ivalue);
    set_lev_phase(vp, xp, level, cix, ivalue);
}

// assign and, unless the trail itself is the queue, remember to
// propagate the literal made false
static inline void put_l(varp_t* vp, lit_t xl, ival_t ivalue,
			 cix_t cix, int level)
{
    put_nq_l(vp, xl, ivalue, cix, level);
    if (vp->opt.qtype != q_fifo)
	qs_push(vp, (ivalue == I_TRUE) ? neg_l(xl) : xl);
}

static void init_level(varp_t* vp, int level)
{
    ASSERT(level < (int)dynvar_size(vp->bnd));

    DBG_ORDER("%sInit_level @%d\r\n", indent(level), level);
    vp->bnd[level].decision = LIT_FALSE;
    vp->bnd[level].t  = uUNDEF;
    vp->bnd[level].offs = 0;
    vp->bnd[level].size = 0;
}

// resize binding stack to include 'level'
static int resize_levels(varp_t* vp, size_t level)
{
    size_t n = dynvar_size(vp->bnd);
    int i;
    if (dynvar_resize(vp->bnd, level+1) < 0)
	return -1;
    for (i = (int)n; i <= (int)level; i++)
	init_level(vp, i);
    return 0;
}

// pop level
static int pop_level(varp_t* vp)
{
    int cur = vp->level;
    int level = cur-1;
    
    if (level >= 0) {
	vp->num_bound -= vp->bnd[level].size;
	vp->level = level;
	if (vp->qhead > trail_top(vp))
	    vp->qhead = trail_top(vp);
	set_min_level(vp);
	DBG("%sPop_level: @%d, t=%s, decision=%s\r\n",
	    indent(level), level, bnd_state_name[vp->bnd[level].t],
	    format_lit(vp, vp->bnd[level].decision));
    }
    return level;
}

// push level, return the starting level
static int push_level(varp_t* vp)
{
    int cur = vp->level;
    int level = cur+1;
    
    if (level >= (int)dynvar_size(vp->bnd))
	resize_levels(vp, level);
    vp->bnd[level].offs = vp->bnd[cur].offs + vp->bnd[cur].size;
    vp->num_bound += vp->bnd[cur].size;
    vp->level = level;
    set_max_level(vp);

    DBG("%sPush_level: @%d, t=%s, decision=%s\r\n",
	indent(level), level, bnd_state_name[vp->bnd[level].t],
	format_lit(vp, vp->bnd[level].decision));
    return cur;
}

static void unbind_level(varp_t* vp, int level)
{
    bindings_t* bp = &vp->bnd[level];
    int size = bp->size;
    lit_t* bpv = bindings(vp, bp);
    int i;
    
    DBG_ORDER("%sUnbind_level @%d\r\n", indent(level), level);

    // unbind in bind order 
    for (i = size-1; i >= 0; i--) {
	lit_t xl = bpv[i];
	ASSERT(var_l(vp, xl)->bl == LIT_NONE);
	DBG_BCP("%sUnbind %s\r\n",indent(level),format_lit(vp,xl));
	// remember phase, but skip decision
	// (may have to check that bvp[0] really is a decision)
	// if ( i>0 ) var_l(vp, xl)->phase = 2|L_SIGN(xl);
	pb_unassign(vp, xl);
	order_unbind(vp, xl);
	set_lev(vp, xl, -1, CLAUSE_NONE);
    }
    vp->bnd[level].size = 0;
    if (vp->qhead > bp->offs)   // nothing above this level is pending now
	vp->qhead = bp->offs;
    vp->qn = 0;
}

static void ll_init(literal_t* lp, variable_t* var, bool_t neg)
{
    lp->ws       = NULL;
    lp->nws      = 0;
    lp->cws      = 0;
    lp->pws      = NULL;
    lp->npws     = 0;
    lp->cpws     = 0;
    lp->xref     = NULL;
    lp->sref     = NULL;
}

static void var_init(varp_t* vp, variable_t* var, int ix)
{
    var->ix         = ix;
    var->bl         = LIT_NONE;
    var->act        = 0.0;
    var->rank       = ix;
    var->hpos       = -1;
    clr_vv(vp, var);
    ll_init(&var->lit[LIT_POS], var, false);
    ll_init(&var->lit[LIT_NEG], var, true);
}

// return 1 if literal array a is equal to literal array b, return 0 otherwise
// LIT_MARK0
static int clause_is_equal(varp_t* vp, lit_t* a, lit_t* b, int size)
{
    int i;
    int all_marked = 1;

    // unordered compare
    for (i = 0; i < size; i++)  // mark all in A
	set_marks(vp, a[i], LIT_MARK0);
    for (i = 0; all_marked && (i < size); i++)
	all_marked = is_marked(vp, b[i], LIT_MARK0);
    for (i = 0; i < size; i++)  // mark all in A
	clr_marks(vp, a[i], LIT_MARK0);
    return all_marked;
}

// allocate / resize clause hash table
static int hashtab_grow(varp_t* vp)
{
    size_t size0 = dynvar_size(vp->hashtab);
    size_t size  = next_pow2(size0);
    int i;

    if (dynvar_resize(vp->hashtab, size) < 0)
	return -1;
    // move elements that rehash to the upper part
    for (i = 0; i < (int)size0; i++) {
	slist_iter_t iter;
	slist_iter_init(&iter, &vp->hashtab[i]);

	while(!slist_iter_eol(&iter)) {
	    hlink_t* hp = slist_iter_current(&iter);
	    int j = hp->hvalue & (size-1);  // hash with new size
	    if (i == j) // element stay
		slist_iter_next(&iter);
	    else { // element move to new location j=(i+2^r) (top half)
		slist_iter_remove(&iter);
		slist_insert_last(&vp->hashtab[j], hp);
	    }
	}
    }
    return 0;
}

static int hlink_insert(varp_t* vp, hlink_t* hp)
{
    int i;
    if (vp->hnum+1 >= dynvar_size(vp->hashtab)) {
	if (hashtab_grow(vp) < 0)
	    return -1;
    }
    i = hp->hvalue & (dynvar_size(vp->hashtab)-1);
    slist_insert_last(&vp->hashtab[i], hp);
    vp->hnum++;
    return 0;
}

static int hash_unlink(varp_t* vp, clause_t* cp)
{
    int i = cp->hvalue & (dynvar_size(vp->hashtab)-1);
    slist_iter_t iter;
    slist_iter_init(&iter, &vp->hashtab[i]);

    while(!slist_iter_eol(&iter)) {
	hlink_t* hp = slist_iter_current(&iter);    
	if (hp->cix == cp->cix) {
	    slist_iter_remove(&iter);
	    obj_free(&vp->hlink_allocator, hp);
	    return 0;
	}
	slist_iter_next(&iter);
    }
    DBG("clause %d not found in hash table\r\n", cp->cix);
    return -1;
}

static hlink_t* hlink_lookup(varp_t* vp,lit_t* lit,size_t size,uint32_t hvalue)
{
    size_t hsize = dynvar_size(vp->hashtab);
    if (hsize > 0) {
	int i = hvalue & (hsize-1);
	slist_iter_t iter;
	slist_iter_init(&iter, &vp->hashtab[i]);

	while(!slist_iter_eol(&iter)) {
	    hlink_t* hp = slist_iter_current(&iter); 
	    if (hp->hvalue == hvalue) {
		clause_t* cp = get_clause(vp, hp->cix);
		ASSERT(cp != NULL);
		if ((cp->size == size) && clause_is_equal(vp,lit,cp->lit,size))
		    return hp;
	    }
	    slist_iter_next(&iter);
	}
    }
    return NULL;
}

#ifdef USE_CLAUSE_SEGMENTS
// demo code to scan all clauses in a segment
static void scan_seg_clauses(varp_t* vp, clause_segment_t* seg)
{
    int i;
    uint8_t* ptr = seg->data;
    
    for (i = 0; i < (int)seg->nallocated; i++) {
	clause_t* cp;
	ptr = (uint8_t*) ALIGN(ptr, CLAUSE_ALIGNMENT);
	cp = (clause_t*) ptr;
	// do something to cp
	ptr += sizeof(clause_t) + sizeof(lit_t)*cp->size;
    }
}
#endif

#ifdef USE_CLAUSE_SEGMENTS
static clause_segment_t* new_clause_segment(varp_t* vp, int si,
					    size_t segment_size)
{
    clause_segment_t* seg;

    if (segment_size > MAX_CLAUSE_SEGMENT_SIZE)
	return NULL;

    if ((seg = VARP_ALLOC(sizeof(clause_segment_t)+segment_size)) != NULL) {
	seg->next = NULL;
	seg->nallocated = 0;
	seg->ndeleted = 0;
	seg->si = si;
	seg->size = segment_size;
	seg->ptr = seg->data;
	seg->end = seg->data + segment_size; // outside!
	vp->num_segs++;
	printf("num_segs = %ld\r\n", vp->num_segs);
    }
    return seg;
}
#endif

#ifdef USE_CLAUSE_SEGMENTS
static clause_t* clause_seg_alloc(varp_t* vp, int si, size_t size)
{
    size_t nbytes = sizeof(clause_t) + sizeof(lit_t)*size;    
    clause_segment_t* segp;
    clause_t* cp;
    uint8_t* ptr;

    if ((segp = vp->clauseseg[si]) == NULL)
	segp = vp->clauseseg[si] = new_clause_segment(vp, si, DEF_SEGMENT_SIZE);
    if (segp->ptr + nbytes + CLAUSE_ALIGNMENT > segp->end) {
	clause_segment_t* segp1;
	segp1 = new_clause_segment(vp, si, DEF_SEGMENT_SIZE);
	segp1->next = segp;
	vp->clauseseg[si] = segp1;
	segp = segp1;
    }
    ptr = (uint8_t*) ALIGN(segp->ptr, CLAUSE_ALIGNMENT);
    cp  = (clause_t*) ptr;
    cp->offset = ptr - segp->data;
    cp->dynamic = 0;
    segp->ptr = ptr + nbytes;
    segp->nallocated++;
    return cp;
}
#endif

static clause_t* clause_dyn_alloc(varp_t* vp, size_t size)
{
    size_t nbytes = sizeof(clause_t) + sizeof(lit_t)*size;
    clause_t* cp;
#if defined(__WIN32__) || defined(_WIN32)
    if ((cp = _aligned_malloc(nbytes, CLAUSE_ALIGNMENT)) == NULL) {
      return NULL;
    }
#else
    if (posix_memalign((void**)&cp, CLAUSE_ALIGNMENT, nbytes) != 0) {
	// fixme: maybe handler return value as errno...
	return NULL;
    }
#endif
    cp->dynamic = 1;
    cp->offset = 0;
    return cp;
}

static clause_t* clause_alloc(varp_t* vp, int si, size_t size)
{
    UNUSED(vp);
    clause_t* cp;

    if (size < 1)
	return NULL;

    if (size <= MAX_CLAUSE_LENGTH) {
#ifdef USE_CLAUSE_SEGMENTS
	cp = clause_seg_alloc(vp, si, size);
#else
	cp = clause_dyn_alloc(vp, size);
#endif
    }
    else
	cp = clause_dyn_alloc(vp, size);

    if ((((intptr_t)cp) & (CLAUSE_ALIGNMENT-1)) != 0) {
	printf("clause aligment error\n");
    }

    if (cp != NULL) {
	cp->size = size;  // used
	cp->lsize = size; // allocated
	cp->mon = 0;
	cp->pbtmp = 0;      // a real clause; release_reason frees only a rule's reason
	// cp->select = (size > 3) ? 3 : size-1;
	cp->dead = 0;
	cp->conflict = 0;
	cp->watched = 0;
	cp->unwatch = 0;
	cp->delete = 0;
    }
    return cp;
}

static void clause_free(varp_t* vp, clause_t* cp)
{
    if (cp != NULL) {
	cix_t cix = cp->cix;
	int si = GET_SI(cix);
	if ((si != ALPHA) && vp->opt.hash)
	    hash_unlink(vp, cp);
	set_clause(vp, cix, NULL);
	vp->cnum[si]--;
	if (cp->dynamic) {
#if defined(__WIN32__) || defined(_WIN32)
	    _aligned_free(cp);
#else
	    free(cp);
#endif	    
	}
	else {
	    clause_segment_t* segp = (clause_segment_t*)
		((uint8_t*)cp) - (cp->offset + sizeof(clause_segment_t));
	    cp->delete = 1;    // marked for deletion
	    segp->ndeleted++;
	    ASSERT(si == segp->si);
	    vp->cfree[si]++;
	    // if (ndeleted == nallocted) reset block
	    // if (clause was last allocated) back poinrt
	    // if (ndeleted > 0.5*nallocated) collect
	}
    }
}

static clause_t* clause_copy(varp_t* vp, clause_t* cp)
{
    if (cp != NULL) {
	clause_t* copy;
	if ((copy = clause_alloc(vp, GET_SI(cp->cix), cp->size)) == NULL)
	    return NULL;
	memcpy(copy->lit, cp->lit, cp->size*sizeof(lit_t));
	return copy;
    }
    return NULL;
}

// if clause is already installed return index to installed clause if success
// return CLAUSE_NONE otherwise

static cix_t clauseset_find(varp_t* vp, lit_t* lit, size_t size,
		     int si, uint32_t hvalue)
{
    int i;
    int n = (int)dynvec_size(vp->clauseset, si);
    for (i = 0; i < n; i++) {
	clause_t* cp = get_clause(vp, MAKE_CIX(si,i));
	if ((cp != NULL) &&
	    (cp->size == size) &&
	    (cp->hvalue == hvalue) &&
	    clause_is_equal(vp, lit, cp->lit, size)) {
	    return cp->cix;
	}
    }
    return CLAUSE_NONE;
}

cix_t clause_find(varp_t* vp, lit_t* lit, size_t size)
{
    uint32_t hvalue = literal_array_hash(vp, lit, size);

    if (vp->opt.hash) {
	hlink_t* hp;
	if ((hp = hlink_lookup(vp,lit,size,hvalue)) != NULL)
	    return hp->cix;
    }
    else {
	int si;
	DBG("warning slow clause_find in use\r\n");
	for (si = 0; si < NUM_CSET; si++) {
	    cix_t cix;
	    if ((cix = clauseset_find(vp,lit,size,si,hvalue)) != CLAUSE_NONE)
		return cix;
	}
    }
    return CLAUSE_NONE;
}

static int clause_hash_insert(varp_t* vp, clause_t* cp)
{
    hlink_t* hp;

    if ((hp = obj_alloc(&vp->hlink_allocator)) == NULL)
	return -1;
    hp->hvalue = cp->hvalue;
    hp->cix  = cp->cix;
    return hlink_insert(vp, hp);
}

// insert all clauses in a clauseset
static int clauseset_hash_insert(varp_t* vp, int si)
{
    int i;
    size_t n = dynvec_size(vp->clauseset, si);

    DBG("clauseset_hash_insert: si=%dm n=%ld\r\n", si, n);

    for (i = 0; i < (int)n; i++) {
	clause_t* cp = get_clause(vp, MAKE_CIX(si,i));
	if (cp != NULL) {
	    if (clause_hash_insert(vp, cp) < 0)
		return -1;
	}
    }
    return 0;
}

static cix_t clause_insert(varp_t* vp, int si, clause_t* cp, uint32_t hvalue)
{
    uint32_t ix = dynvec_size(vp->clauseset, si);
    cix_t cix = MAKE_CIX(si,ix);

    cp->cix    = cix;
    cp->stamp  = vp->counter[BCP_COUNTER];
    cp->hvalue = hvalue;

    if (dynvec_resize(vp->clauseset, si, ix+1) < 0)
	return CLAUSE_NONE;

    vp->cnum[si]++;
    if (si == GAMMA) {  // learnt: count for the statistics, never decremented
	vp->counter[LEARNT_COUNTER]++;
	vp->counter[LEARNT_LITERAL_COUNTER] += cp->size;
    }
    set_clause(vp, cix, cp);
    if ((si != ALPHA) && vp->opt.hash) { // alphas are not hashed
	if (clause_hash_insert(vp, cp) < 0)
	    return CLAUSE_NONE;
    }
    return cix;
}

static int vif_get_size_t(ErlNifEnv* env,ERL_NIF_TERM arg, size_t* sp)
{
    ErlNifUInt64 value;

    if (!enif_get_uint64(env, arg, &value))
	return 0;
    *sp = value;
    return 1;
}

static int vif_get_si(ErlNifEnv* env, ERL_NIF_TERM arg, int* si)
{
    (void) env;
    int value;

    if (enif_get_int(env, arg, &value)) {
	if ((value >= NUM_CSET) || (value < 0))
	    return 0;
	*si = value;
    }
    else if (EQUAL_KEY(env, delta, arg))
	*si = DELTA;
    else if (EQUAL_KEY(env, gamma, arg))
	*si = GAMMA;
    else if (EQUAL_KEY(env, alpha, arg))
	*si = ALPHA;
    else if (EQUAL_KEY(env, beta, arg))
	*si = BETA;
    else
	return 0;
    return 1;
}

// get primitive lit value
static int vif_get_l(ErlNifEnv* env, varp_t* vp, ERL_NIF_TERM arg, lit_t* l)
{
    int x;

    if (enif_is_true(env, arg))
	*l = LIT_TRUE;
    else if (enif_is_false(env, arg))
	*l = LIT_FALSE;
    else if (enif_get_int(env, arg, &x)) {
	if (x == 0)
	    return 0;
	else if (ABS(x) < (int)dynvar_size(vp->var_map))
	    *l = vindex_l(vp, x);
	else {
	    DBG("literal %d out of range\r\n", x);
	    return 0;
	}
    }
    else
	return 0;
    return 1;
}

static int vif_get_v(ErlNifEnv* env, varp_t* vp, ERL_NIF_TERM arg,
		     variable_t** vpp)
{
    lit_t xp;
    if (!vif_get_l(env, vp, arg, &xp)) return 0;
    *vpp = var_l(vp, xp);
    return 1;
}

// Expect a literal from term input, and lookup the literal
// for substitution
static int vif_get_lit(ErlNifEnv* env, varp_t* vp, ERL_NIF_TERM arg, lit_t* xp)
{
    lit_t xl;
    if (!vif_get_l(env, vp, arg, &xl))
	return 0;
    *xp = resolve_lit(vp, xl);
    return 1;
}

static int vif_get_variable(ErlNifEnv* env, varp_t* vp, ERL_NIF_TERM arg,
			    variable_t** vpp)
{
    variable_t* var;
    lit_t xl;    
    if (!vif_get_v(env, vp, arg, &var))
	return 0;
    while((xl = var->bl) != LIT_NONE)
	var = var_l(vp, xl);
    *vpp = var;
    return 1;
}

static int vif_get_cix(ErlNifEnv* env,varp_t* vp,ERL_NIF_TERM term,cix_t* cixp)
{
    unsigned int cix;
    int ix, si;
    if (!enif_get_uint(env, term, &cix))
	return 0;
    if (IS_PB_CIX(cix)) {    // a rule as a reason
	if (get_rule(vp, PB_RIX(cix)) == NULL)
	    return 0;
	*cixp = cix;
	return 1;
    }
    si = GET_SI(cix);
    if ((ix = GET_IX(cix)) >= (int)dynvec_size(vp->clauseset,si))
	return 0;
    *cixp = cix;
    return 1;
}

// read a clause - list of literals
static int vif_get_lit_list(ErlNifEnv* env, varp_t* vp, ERL_NIF_TERM list,
		     int* lenp, lit_t* clause)
{
    if (clause == NULL) {
	unsigned int len;
	if (!enif_get_list_length(env, list, &len)) {
	    *lenp = -1;
	    return 0;
	}
	*lenp = len;
	return 1;
    }
    else {
	int i;
	int n = *lenp;
	int r = 1;
	STK_BEGIN(ERL_NIF_TERM, elem, n) {
	    if (!enif_get_list(env, list, lenp, elem)) {
		r = 0;
		STK_LEAVE(elem);
	    }
	    n = *lenp;
	    for (i = 0; i < n; i++) {
		if (!vif_get_lit(env, vp, elem[i], &clause[i])) {
		    r = 0;
		    STK_LEAVE(elem);
		}
	    }
	} STK_END(elem);
	return r;
    }
}

static ERL_NIF_TERM make_lit(ErlNifEnv* env, lit_t xl)
{
    return enif_make_int(env, export_l(xl));
}

// Read a list or tuple of literals into vp->tlit!
// return length in lenp
static int vif_load_tlit(ErlNifEnv* env,varp_t* vp,int* lenp,ERL_NIF_TERM arg)
{
    unsigned int n;
    int len;
    const ERL_NIF_TERM* elem;
    
    if (enif_get_list_length(env, arg, &n)) {
	dynvar_resize(vp->tlit, n);
	len = n;  // known length
	if (!vif_get_lit_list(env, vp, arg, &len, vp->tlit))
	    return 0;
	*lenp = len;
	return 1;
    }
    else if (enif_get_tuple(env, arg, &len, &elem)) {
	int i;
	dynvar_resize(vp->tlit, (size_t) len);
	for (i = 0; i < len; i++) {
	    if (!vif_get_lit(env, vp, elem[i], &vp->tlit[i]))
		return 0;
	}
	*lenp = len;
	return 1;
    }
    return 0;
}


// Read a list or tuple of literals into vp->ulit!
// return length in lenp
static int vif_load_ulit(ErlNifEnv* env,varp_t* vp,int* lenp,ERL_NIF_TERM arg)
{
    unsigned int n;
    int len;
    const ERL_NIF_TERM* elem;
    
    if (enif_get_list_length(env, arg, &n)) {
	dynvar_resize(vp->ulit, n);
	len = n;  // known length
	if (!vif_get_lit_list(env, vp, arg, &len, vp->ulit))
	    return 0;
	*lenp = len;
	return 1;
    }
    else if (enif_get_tuple(env, arg, &len, &elem)) {
	int i;
	dynvar_resize(vp->ulit, (size_t) len);
	for (i = 0; i < len; i++) {
	    if (!vif_get_lit(env, vp, elem[i], &vp->ulit[i]))
		return 0;
	}
	*lenp = len;
	return 1;
    }
    return 0;
}

static int sref_del(varp_t* vp, lit_t l, symbol_t* sp, uint32_t pos)
{
    literal_t* lp = l2ll(vp, l);
    size_t n = dynarray_size(lp->sref);

    if (n > 0) {
	int i;
	for (i = 0; i < (int)n; i++) {
	    sref_t* sr = dynarray_element(lp->sref, i);
	    if ((sr->sp == sp) && (sr->pos == pos)) {
		dynarray_delete(lp->sref, i);
		return 0;
	    }
	}
    }
    return -1;  // not found
}

// cleanup symbols elements but leave in place
static void symtab_slot_cleanup(varp_t* vp, dlist_t* list)
{
    dlist_iter_t iter;

    dlist_iter_init(&iter, list);
    while(!dlist_iter_end(&iter)) {
	size_t n;
	int i;
	symbol_t* sp = dlist_iter_current(&iter);
	symbol_t* sp1 = sp;
	VARP_FREE(sp->name);
	VARP_FREE(sp->index);	
	n = dynvar_size(sp->lit);
	for (i = 0; i < (int)n; i++) {
	    if (sref_del(vp, sp->lit[i], sp, i) < 0)
		return;
	}
	dynvar_clear(sp->lit);
	dlist_iter_next(&iter);
	obj_free(&vp->sym_allocator, sp1);
    }
}

static void cleanup(varp_t* vp)
{
    int si;
    int i;

    for (i = vp->symtop; i >= 0; i--) {
	if (vp->symstack[i].symtab) {
	    size_t size = dynvar_size(vp->symstack[i].symtab);
	    int j;
	    for (j = 0; j < (int)size; j++)
		symtab_slot_cleanup(vp, &vp->symstack[i].symtab[j]);
	    dynvar_clear(vp->symstack[i].symtab);
	}
	vp->symstack[i].snum = 0;
    }

    for (i = 1; i < (int)dynvar_size(vp->var_map); i++) {
	dynarray_destroy(vp, vp->var_map[i]->lit[0].xref);
	dynarray_destroy(vp, vp->var_map[i]->lit[1].xref);
	if (vp->var_map[i]->lit[0].ws) VARP_FREE(vp->var_map[i]->lit[0].ws);
	if (vp->var_map[i]->lit[1].ws) VARP_FREE(vp->var_map[i]->lit[1].ws);
	if (vp->var_map[i]->lit[0].pws) VARP_FREE(vp->var_map[i]->lit[0].pws);
	if (vp->var_map[i]->lit[1].pws) VARP_FREE(vp->var_map[i]->lit[1].pws);
	dynarray_destroy(vp, vp->var_map[i]->lit[0].sref);
	dynarray_destroy(vp, vp->var_map[i]->lit[1].sref);	
    }
    for (i = 0; i < (int)dynvar_size(vp->rules); i++) {
	if (vp->rules[i] != NULL) pb_free(vp->rules[i]);
    }
    dynvar_clear(vp->rules);
    dynvar_clear(vp->plit);

    dynvar_clear(vp->var_map);
    dynvar_clear(vp->bnd_map);
    dynvar_clear(vp->qs);
    dynvar_clear(vp->heap);

    dynvar_clear(vp->lit_mark);
    dynvar_clear(vp->lit_value);
    vp->lit_overlay = NULL;

    dynvar_clear(vp->var_lev);

    dynvar_clear(vp->mark_stack);

    // turn off, avoid free all hash links clause_free
    dynvar_clear(vp->hashtab);
    vp->hnum = 0;
    vp->opt.hash = false; // avoid unlink in clause_free

    for (si = 0; si < NUM_CSET; si++) {
	clause_segment_t* seg;
	if (vp->clauseset[si] != NULL) {
	    clause_t** cm = vp->clauseset[si];
	    size_t n = dynvec_size(vp->clauseset,si);
	    int i;
	    for (i = 0; i < (int)n; i++) {
		clause_t* cp = cm[i];
		clause_free(vp, cp);
	    }
	}
	dynarray_clear(&vp->clauseset_dyn_[si]);
	vp->clauseset[si] = NULL;
	seg = vp->clauseseg[si];
	while(seg != NULL) {
	    clause_segment_t* seg_next = seg->next;
	    ASSERT(seg->nallocated == seg->ndeleted);
	    VARP_FREE(seg);
	    seg = seg_next;
	}
	vp->clauseseg[si] = NULL;
    }

    dynvar_clear(vp->bnd);
    dynvar_clear(vp->tlit);
    dynvar_clear(vp->ulit);

    for (i = 0; i < (int)dynvar_size(vp->xopt); i++) {
	if (vp->xopt[i].data) VARP_FREE(vp->xopt[i].data);
    }
    dynvar_clear(vp->xopt);

    allocator_cleanup(&vp->dyn_allocator);
    allocator_cleanup(&vp->var_allocator);
    allocator_cleanup(&vp->sym_allocator);
    allocator_cleanup(&vp->sub_allocator);
    allocator_cleanup(&vp->hlink_allocator);
}


static void default_config(varp_config_t* conf)
{
    conf->qtype = q_lifo;
    conf->xref  = false;
    conf->hash  = false;
    conf->vsids = true;
    conf->decay = 0.0;
    conf->init_phase = I_TRUE;
    conf->use_phase = false;
    conf->all_used  = false;
    conf->vsize  = DEFAULT_MAP_VSIZE;
    conf->csize  = DEFAULT_MAP_CSIZE;
    conf->seed   = 0;
    // hi level flags
    conf->carry = ign;
    conf->borrow = ign;
    conf->overflow = ign;
    conf->divz = ign;
    conf->icase = false;
}

static int vif_bool_config(ErlNifEnv* env,const ERL_NIF_TERM value,bool_t* var)
{
    if (enif_is_true(env, value))
	*var = true;
    else if (enif_is_false(env, value))
	*var = false;
    else
	return 0;
    return 1;
}

static int vif_ival_config(ErlNifEnv* env,const ERL_NIF_TERM value,ival_t* var)
{
    if (enif_is_true(env, value))
	*var = I_TRUE;
    else if (enif_is_false(env, value))
	*var = I_FALSE;
    else if (enif_is_undefined(env, value))
	*var = I_UNDEF;
    else
	return 0;
    return 1;
}

static int vif_ignore_config(ErlNifEnv* env,const ERL_NIF_TERM value,
			     ignore_t* var)
{
    if (enif_is_true(env, value))
	*var = true;
    else if (enif_is_false(env, value))
	*var = false;
    else if (EQUAL_KEY(env, ignore, value))
	*var = ign;
    else
	return 0;
    return 1;
}

// set config parameters
static int vif_setopt(ErlNifEnv* env,
		      const ERL_NIF_TERM key_arg,
		      const ERL_NIF_TERM value,
		      varp_config_t* opt)
{
    nif_ctx_t* ctx = (nif_ctx_t*) enif_priv_data(env);
    int optval;
    ERL_NIF_TERM key;

    if (!get_key(env, key_arg, &key))
	return 0;
    if ((optval = lookup_atom(ctx->opt_hash, OPT_HASH_SIZE, key)) < 0)
	return 0;
    switch(optval) {
    case OPT_SIZE: {
	if (EQUAL_KEY(env, default, value))
	    opt->vsize = DEFAULT_MAP_VSIZE;
	else if (!vif_get_size_t(env, value, &opt->vsize))
	    return 0;
	else if ((opt->vsize < 2) || (opt->vsize > INIT_MAP_VSIZE))
	    return 0;
	return 1;
    }
    case OPT_QTYPE: {
	if (EQUAL_KEY(env, fifo, value))
	    opt->qtype = q_fifo;
	else if (EQUAL_KEY(env, lifo, value))
	    opt->qtype = q_lifo;
	else if (EQUAL_KEY(env, recursive, value))
	    opt->qtype = q_recursive;
	else
	    return 0;
	return 1;
    }
    case OPT_XREF:
	return vif_bool_config(env, value, &opt->xref);
    case OPT_VSIDS:
	return vif_bool_config(env, value, &opt->vsids);
    case OPT_HASH:
	return vif_bool_config(env, value, &opt->hash);
    case OPT_USE_PHASE:
	return vif_bool_config(env, value, &opt->use_phase);
    case OPT_ALL_USED:
	return vif_bool_config(env, value, &opt->all_used);
    case OPT_INIT_PHASE:
	return vif_ival_config(env, value, &opt->init_phase);
    case OPT_CARRY:
	return vif_ignore_config(env, value, &opt->carry);
    case OPT_BORROW:
	return vif_ignore_config(env, value, &opt->borrow);
    case OPT_OVERFLOW:
	return vif_ignore_config(env, value, &opt->overflow);
    case OPT_DIVZ:
	return vif_ignore_config(env, value, &opt->divz);
    case OPT_ICASE:
	return vif_bool_config(env, value, &opt->icase);
    case OPT_SEED: {
	uint64_t seed;
	if (!enif_get_uint64(env, value, &seed))
	    return 0;
	opt->seed = seed;
	return 1;
    }
    case OPT_DECAY: {
	double d;
	if (!enif_get_double(env, value, &d))
	    return 0;
	opt->decay = d;
	return 1;
    }
    default:
	return 0;
    }
}

static int vif_new_config(ErlNifEnv* env,
			  const ERL_NIF_TERM key,
			  const ERL_NIF_TERM value,
			  varp_new_opt_t* opt)
{
    if (!vif_setopt(env, key, value, &opt->config))
	return 0;
    return 1;
}

static int vif_clone_config(ErlNifEnv* env,
			    const ERL_NIF_TERM key,
			    const ERL_NIF_TERM value,
			    varp_clone_opt_t* opt)
{
    if (vif_setopt(env, key, value, &opt->config))
	return 1;
    else {
	if (EQUAL_KEY(env, level, key)) {
	    int level;
	    if (!enif_get_int(env, value, &level)) return 0;
	    if (level < -1) return 0;
	    opt->level = level;
	    return 1;
	}
	else if (EQUAL_KEY(env, set, key)) {
	    int si;
	    if (!vif_get_si(env, value, &si)) {
		int len = 4; // max 4 elements
		ERL_NIF_TERM set[4];
		int i;
		if (!enif_get_list(env, value, &len, set))
		    return 0;
		for (i = 0; i < (int) len; i++) {
		    if (!vif_get_si(env, set[i], &si))
			return 0;
		    opt->clauseset |= (1 << si);
		}
		return 1;
	    }
	    opt->clauseset |= (1 << si);
	    return 1;
	}
	else if (EQUAL_KEY(env, queue, key)) {
	    int queue;
	    if (!enif_get_boolean(env, value, &queue))
		return 0;
	    opt->queue = queue;
	    return 1;
	}
    }
    return 0;
}

static int parse_new_opts(ErlNifEnv* env,ERL_NIF_TERM map,varp_new_opt_t* opt)
{
    ERL_NIF_TERM key, value;
    ErlNifMapIterator iter;

    if (!enif_map_iterator_create(env, map, &iter, ERL_NIF_MAP_ITERATOR_FIRST))
	return 0;

    while (enif_map_iterator_get_pair(env, &iter, &key, &value)) {
	DBG("parse key:%T, value:%T\r\n", key, value);
	if (!vif_new_config(env, key, value, opt)) {
	    enif_map_iterator_destroy(env, &iter);
	    return 0;
	}
	enif_map_iterator_next(env, &iter);
    }
    enif_map_iterator_destroy(env, &iter);
    return 1;
}

// return hash slot for symbol given table size
static inline int symbol_slot(symbol_t* sp, size_t size)
{
    return sp->hvalue & (size-1);
}

static int symtab_grow(varp_t* vp)
{
    int top = vp->symtop;
    size_t size0 = dynvar_size(vp->symstack[top].symtab);
    size_t size  = next_pow2(size0);
    int i;
    int slot;
    
    DBG("symtab_grow\r\n");

    if (dynvar_resize(vp->symstack[top].symtab, size) < 0)
	return -1;
    for (i = 0; i < (int)(size-size0); i++)
	dlist_init(&vp->symstack[top].symtab[size0+i]);

    // move elements that rehash the lower part and move elements
    // that rehash to the upper part
    for (slot = 0; slot < (int)size0; slot++) {
	symbol_t* sp = dlist_first(&vp->symstack[top].symtab[slot]);
	while (sp != NULL) {
	    int new_slot = symbol_slot(sp, size);
	    DBG("move from %d to %d\r\n", slot, new_slot);
	    if (slot == new_slot) // element stay
		sp = dlist_next(sp);
	    else {
		symbol_t* tmp = dlist_next(sp);
		dlist_remove(&vp->symstack[top].symtab[slot], sp);
		dlist_insert_last(&vp->symstack[top].symtab[new_slot], sp);
		sp = tmp;
	    }
	}
    }
    return 0;
}

int compare_name(bool_t icase, char* name1, char* name2, size_t len)
{
    if (icase)
	return strncasecmp(name1, name2, len);
    else
	return strncmp(name1, name2, len);
}

static symbol_t* symbol_lookup(varp_t* vp,
			       ErlNifBinary* name,
			       ErlNifBinary* index,
			       uint32_t hvalue, int* slotp)
{
    int top = vp->symtop;
    size_t hsize = dynvar_size(vp->symstack[top].symtab);
    if (hsize > 0) {
	int slot = hvalue & (hsize-1);
	// fixme: use dlist_iter!
	symbol_t* sp = dlist_first(&vp->symstack[top].symtab[slot]);
	while (sp != NULL) {
	    if ((sp->hvalue == hvalue) &&
		(name->size == sp->namelen) &&
		(index->size == sp->indexlen) &&
		(compare_name(vp->opt.icase,
			      (char*)name->data,
			      (char*)sp->name,sp->namelen) == 0) &&
		(memcmp(sp->index, index->data, sp->indexlen) == 0)) {
		if (slotp) *slotp = slot;
		return sp;
	    }
	    sp = dlist_next(sp);
	}
    }
    return NULL;
}

// create a new symbol
static symbol_t* symbol_create(varp_t* vp,
			       ErlNifBinary* name,
			       ErlNifBinary* index,
			       uint32_t hvalue,
			       lit_t* lit, size_t n,
			       ERL_NIF_TERM type,
			       bool_t is_scalar)
{
    symbol_t* sp;

    if ((sp = obj_alloc(&vp->sym_allocator)) == NULL)
	return NULL;
    sp->is_scalar = is_scalar;
    sp->hvalue = hvalue;
    if (dynvar_init(sp->lit, n) < 0)
	return NULL;
    if (dynvar_resize(sp->lit, n) < 0)
	return NULL;
    memcpy(sp->lit, lit, sizeof(lit_t)*n);
    // copy term or binary (add +1 for nil termination)
    sp->name = VARP_ALLOC(name->size+1);
    memcpy(sp->name, name->data, name->size);
    sp->name[name->size] = '\0';
    sp->namelen = name->size;

    sp->index = VARP_ALLOC(index->size);
    memcpy(sp->index, index->data, index->size);
    sp->indexlen = index->size;

    sp->type = type;
    DBG("create symbol '%s'\r\n", symbol_strname(sp));
    return sp;
}

// copy symbol from other context into vp
static symbol_t* symbol_copy(varp_t* vp, symbol_t* sp0)
{
    symbol_t* sp;
    size_t n;
    int i;
    if ((sp = obj_alloc(&vp->sym_allocator)) == NULL)
	return NULL;
    sp->is_scalar = sp0->is_scalar;
    sp->hvalue = sp0->hvalue;
    n = dynvar_size(sp0->lit);
    if (dynvar_init(sp->lit, n) < 0)
	return NULL;
    if (dynvar_resize(sp->lit, n) < 0)
	return NULL;    
    // copy literals into new context
    for (i = 0; i < (int)n; i++) {
	int x = export_l(sp0->lit[i]);
	sp->lit[i] = vindex_l(vp, x);
    }
    // copy name and index
    sp->name = VARP_ALLOC(sp0->namelen+1);
    memcpy(sp->name, sp0->name, sp0->namelen);
    sp->name[sp0->namelen] = '\0';
    sp->namelen = sp0->namelen;

    sp->index = VARP_ALLOC(sp0->indexlen);
    memcpy(sp->index, sp0->index, sp0->indexlen);
    sp->indexlen = sp0->indexlen;    

    sp->type = sp0->type;
    
    return sp;
}

// insert the symbol into the symbol table
static int symbol_insert(varp_t* vp,symbol_t* sp)
{
    int top = vp->symtop;
    int slot;
    if (vp->symstack[top].snum+1 >=
	dynvar_size(vp->symstack[top].symtab)) // rehash
	symtab_grow(vp);
    sp->tab = top;
    slot = symbol_slot(sp, dynvar_size(vp->symstack[top].symtab));
    dlist_insert_last(&vp->symstack[top].symtab[slot], sp);
    vp->symstack[top].snum++;
    DBG("inserted symbol '%s' slot = %d\r\n", symbol_strname(sp), slot);
    return 0;
}

static int sref_add(varp_t* vp, lit_t l, symbol_t* sp, uint32_t pos)
{
    literal_t* lp = l2ll(vp, l);
    sref_t* sr;

    if (lp->sref == NULL)
	lp->sref = dynarray_empty(vp, sizeof(sref_t));
    if ((sr = dynarray_add(lp->sref)) == NULL)
	return -1;
    sr->sp = sp;
    sr->pos = pos;
    return 0;
}


// setup data-structure used by vp
static int setup(varp_t* vp, varp_config_t* config)
{
    size_t vsize, csize;
    int i, j;

    if (dynvar_init(vp->xopt, 8) < 0)
	goto error;
    
    vp->opt = *config;

    vsize = MAX(1, vp->opt.vsize);
    csize = vp->opt.csize;

    // vp->nmarked = 0;
    // vp->marked_head = NULL;
    // vp->marked_tailp = &(vp->marked_head);

    if (dynvar_init(vp->var_map, vsize) < 0)
	goto error;
    DBG("var_map init\r\n");

    dynvar_resize(vp->var_map, 1); // set size = 1 (include first constant)

    DBG("var_map resize\r\n");

    if (dynvar_init(vp->bnd_map, vsize) < 0)
	goto error;
    if (dynvar_init(vp->qs, vsize) < 0)
	goto error;
    vp->qn = 0;
    if (dynvar_init(vp->heap, vsize) < 0)
	goto error;
    vp->var_inc = 1.0;
    vp->heap_dirty = 1;

    cdlist_init(&vp->order_list);
    vp->top = NULL;

    if (dynvar_init(vp->lit_mark, 2*vsize) < 0)
	goto error;
    memset(vp->lit_mark, 0, 2*vsize*sizeof(markbits_t));

    if (dynvar_init(vp->lit_value, 2*vsize) < 0)
	goto error;
    vp->lit_overlay = (uint16_t*) vp->lit_value;

    if (dynvar_init(vp->var_lev, vsize) < 0)
	goto error;
    for (i = 0; i < (int)vsize; i++) {
	vp->var_lev[i].level = -1;	
	vp->var_lev[i].implication_clause = CLAUSE_NONE;
	vp->var_lev[i].phase = vp->opt.init_phase;
    }
    if (dynvar_init(vp->mark_stack, DYN_MARK_INIT) < 0)
	goto error;

    // default top level symbol table
    if (dynvar_init(vp->symstack[0].symtab, DYN_SYMTAB_INIT) < 0)
	goto error;
    dynvar_resize(vp->symstack[0].symtab, DYN_SYMTAB_INIT);
    for (j=0; j < DYN_SYMTAB_INIT; j++)
	dlist_init(&vp->symstack[0].symtab[j]);
    vp->symstack[0].snum  = 0;    

    // other levels are kept small 
    for (i = 1; i < MAX_NUM_SYMSTACKS; i++) {
	if (dynvar_init(vp->symstack[i].symtab, 0) < 0)
	    goto error;
	vp->symstack[i].snum  = 0;
    }
    vp->symtop = 0;

    if (dynvar_init(vp->hashtab, DYN_HASHTAB_INIT) < 0)
	goto error;
    
    vp->hnum  = 0;

    dynvec_init(vp->clauseset,DELTA, csize);
    dynvec_init(vp->clauseset,GAMMA, 0);
    dynvec_init(vp->clauseset,BETA,  0);
    dynvec_init(vp->clauseset,ALPHA, 0);

    vp->num_segs = 0;
    for (i = 0; i < NUM_CSET; i++) {
	vp->clauseseg[i] = NULL;
	vp->cnum[i]  = 0;
	vp->coffs[i] = 0;
	vp->cfree[i] = 0;
	vp->cdead[i] = 0;
    }

    if (dynvar_init(vp->rules, 0) < 0)
	return -1;
    if (dynvar_init(vp->plit, 0) < 0)
	return -1;
    if (dynvar_init(vp->tlit, 0) < 0)
	goto error;
    if (dynvar_init(vp->ulit, 0) < 0)
	goto error;    

    if (dynvar_init(vp->unwatch, 0) < 0)
	goto error;

    if (allocator_init(&vp->dyn_allocator, sizeof(dynarray_t)) < 0)
	goto error;
    if (allocator_init(&vp->var_allocator, sizeof(variable_t)) < 0)
	goto error;
    if (allocator_init(&vp->sym_allocator, sizeof(symbol_t)) < 0)
	goto error;
    if (allocator_init(&vp->sub_allocator, sizeof(subscription_t)) < 0)
	goto error;
    if (allocator_init(&vp->hlink_allocator, sizeof(hlink_t)) < 0)
	goto error;

    vp->qhead = 0;

    dynvar_init(vp->bnd, 0);
    resize_levels(vp, DYN_UNDO_INIT);

    vp->num_bound = 0;
    vp->report_index = 0;
    dlist_init(&vp->subs);
    vp->level = 0;

    // transient statistics
    vp->max_level = 0;
    vp->min_level = MAX_INT32;
    vp->max_bound = 0;

    vp->max_conflicting = MAX_CONFLICTING;
    memset(vp->counter, 0, sizeof(vp->counter));
    
    var_init(vp, &vp->constant, 0);
    vp->var_map[0] = &vp->constant;
    set_vv(vp, &vp->constant, I_TRUE);

    arc4_init(&vp->as);
    varp_set_seed(vp, vp->opt.seed);
    vp->asb = 0;
    vp->phase_shift = 8;

    vp->msg_env = enif_alloc_env();
    vp->caller_env = NULL;

    return 0;
error:
    if (vp)
	cleanup(vp);
    return -1;
}

static ERL_NIF_TERM varp_new(ErlNifEnv* env, int argc,
			     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    ERL_NIF_TERM varc;
    varp_new_opt_t opt;

    default_config(&opt.config);

    if (!parse_new_opts(env, argv[0], &opt))
	return enif_make_badarg(env);

    if (!(vp = enif_alloc_resource(varp_res, sizeof(varp_t))))
	goto error;
    memset(vp, 0, sizeof(varp_t));

    if (setup(vp, &opt.config) < 0)
	goto error;

    varc = enif_make_resource(env,vp);
    enif_release_resource(vp);

    return varc;
error:
    if (vp)
	enif_release_resource(vp);
    return enif_make_badarg(env);
}

// return {<<Name>>, [Index]}
static ERL_NIF_TERM symbol_term(ErlNifEnv* env, symbol_t* sp)
{
    ERL_NIF_TERM index;
    ERL_NIF_TERM name;
    uint8_t* data;

    enif_binary_to_term(env,sp->index,sp->indexlen,&index,0);
    
    data = enif_make_new_binary(env, sp->namelen, &name);
    memcpy(data, sp->name, sp->namelen);

    return enif_make_tuple2(env, name, index);
}

// add n variables return index to the first added
static int add_variables(varp_t* vp, size_t n)
{
    size_t k = dynvar_size(vp->var_map);
    size_t m = k + n;
    size_t cap = dynvar_capacity(vp->var_map);
    int i, j;

    if (dynvar_resize(vp->var_map, m) < 0)
	return -1;
    // only update rest of variable/values when capacity grows
    if (dynvar_capacity(vp->var_map) > cap) {
	// printf("var capacity = %ld\n", dynvar_capacity(vp->var_map));
	cap = dynvar_capacity(vp->var_map);
	if (dynvar_set_capacity(vp->bnd_map, cap) < 0)
	    return -1;
	if (dynvar_set_capacity(vp->qs, cap) < 0)
	    return -1;
	if (dynvar_set_capacity(vp->lit_mark, 2*cap) < 0)
	    return -1;
	memset(vp->lit_mark+2*k, 0, 2*(cap-k)*sizeof(markbits_t));

	if (dynvar_set_capacity(vp->lit_value, 2*cap) < 0)
	    return -1;
	vp->lit_overlay = (uint16_t*) vp->lit_value;

	if (dynvar_set_capacity(vp->var_lev, cap) < 0)
	    return -1;
	for (i = k; i < (int)cap; i++) {
	    vp->var_lev[i].level = -1;	
	    vp->var_lev[i].implication_clause = CLAUSE_NONE;
	    vp->var_lev[i].phase = vp->opt.init_phase;
	}
    }

    obj_pre_alloc(&vp->var_allocator, n);
    // printf("pre_alloc = %ld\n", n);
    // printf("obj_alloc = %ld .. %ld\n", k, m);
    for (j = (int)k; j < (int)m; j++) {
	variable_t* var;
	if ((var = obj_alloc(&vp->var_allocator)) == NULL)
	    return -1;
	cdlist_insert_last(&vp->order_list, var);
	var_init(vp, var, j);
	vp->var_map[j] = var;
	if (vp->top == NULL)
	    vp->top = var;
	if (vp->opt.decay > 0.0 && !vp->heap_dirty)
	    heap_insert(vp, var);
    }
    // cdlist_renumber(&vp->order_list);
    return (int)k;
}

// varc:add_variable(Vp:varc()[,Atom:boolean()[,Used:boolen()]) -> integer()
static ERL_NIF_TERM varp_add_variable(ErlNifEnv* env, int argc,
				      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int i;
    int is_atom = 0;
    int is_used = 1;
    markbits_t mark = 0;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);
    if (argc >= 2) {
	if (!enif_get_boolean(env, argv[1], &is_atom))
	    return enif_make_badarg(env);
    }
    if (argc >= 3) {
	if (!enif_get_boolean(env, argv[2], &is_used))
	    return enif_make_badarg(env);
    }    
    if (dynvar_size(vp->var_map) >= VLIMIT)
	return enif_raise_exception(env, ATOM(system_limit));

    if ((i = add_variables(vp, 1)) < 0) {
	return enif_raise_exception(env, ATOM(memory_limit));
    }
    if (is_atom) mark |= VAR_ATOM;
    if (is_used) mark |= VAR_USED;
    set_marks(vp, MAKE_LIT(i,0), mark);
    return enif_make_int(env, i);
}

// varc:add_variable(Vp:varc(),Num:integer()
//         [,Atom:boolean()[,Used:boolean()]]) ->
//  {First:integer(),Last:integer()}
static ERL_NIF_TERM varp_add_variables(ErlNifEnv* env, int argc,
				       const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int i;
    unsigned n;
    int is_atom = 0;
    int is_used = 1;
    int j;
    markbits_t mark = 0;    

    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);
    if (!enif_get_uint(env, argv[1], &n) || (n < 1))
	return enif_make_badarg(env);
    if (argc >= 3) {
	if (!enif_get_boolean(env, argv[2], &is_atom))
	    return enif_make_badarg(env);
    }
    if (argc >= 4) {
	if (!enif_get_boolean(env, argv[3], &is_used))
	    return enif_make_badarg(env);
    }
    if (dynvar_size(vp->var_map)+(n-1) >= VLIMIT)
	return enif_raise_exception(env, ATOM(system_limit));

    if ((i = add_variables(vp, n)) < 0) {
	return enif_raise_exception(env, ATOM(memory_limit));
    }
    if (is_atom) mark |= VAR_ATOM;
    if (is_used) mark |= VAR_USED;
    
    j = i;
    while(n--) {
	set_marks(vp, MAKE_LIT(j,0), mark);
	j++;
    }
    return enif_make_tuple2(env,
			    enif_make_int(env, i),
			    enif_make_int(env, j-1));
}

// note is_scalar => n=1
static ERL_NIF_TERM add_symbol(ErlNifEnv* env, varp_t* vp,
			       ErlNifBinary* name,
			       ErlNifBinary* index,
			       lit_t* lit, size_t n,
			       ERL_NIF_TERM type, // atom()
			       bool_t is_scalar)
{
    uint32_t hvalue;
    symbol_t* sp;
    int i;

    if (vp->opt.icase) 
	hvalue = djb_ihash(name->data, name->size);
    else
	hvalue = djb_hash(name->data, name->size);
    hvalue = djb_hash_update(hvalue, index->data, index->size);
    if ((sp = symbol_lookup(vp,name,index,hvalue,NULL)) != NULL) {
	if (n != dynvar_size(sp->lit))
	    return enif_make_badarg(env);
	for (i = 0; i < (int)n; i++) {
	    if (sp->lit[i] != lit[i])
		return enif_make_badarg(env);
	}
	return enif_make_ok(env);  // ok they are the same
    }

    if ((sp=symbol_create(vp,name,index,hvalue,lit,n,type,is_scalar))==NULL) {
	return enif_make_badarg(env);
    }
    if (symbol_insert(vp, sp) < 0)
	return enif_make_badarg(env);

    for (i = 0; i < (int)n; i++) {
	if (sref_add(vp, lit[i], sp, i) < 0) {
	    return enif_raise_exception(env, ATOM(memory_limit));
	}
    }
    return enif_make_ok(env);
}

static int get_symbol(ErlNifEnv* env, ERL_NIF_TERM arg,
		      ErlNifBinary* name, ErlNifBinary* index)
{
    const ERL_NIF_TERM* elem;
    int arity;        
    
    if (!enif_get_tuple(env, arg, &arity, &elem) || (arity != 2))
	return 0;
    // { Name, Index }
    if (!enif_inspect_iolist_as_binary(env, elem[0], name))
	return 0;
    if (!enif_term_to_binary(env, elem[1], index))
	return 0;
    return 1;
}

// varc:add_symbol(Vp:varc(),
//                 {Name::string()|iolist(),Index::term()},
//                 Literal(s):: x0 | [x1..xn],
//                 Type:atom()) -> ok
static ERL_NIF_TERM varp_add_symbol(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    ErlNifBinary name;
    ErlNifBinary index;
    varp_t* vp;
    lit_t l;
    int len;
    ERL_NIF_TERM r = enif_make_ok(env);
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);

    if (!enif_is_atom(env, argv[3]))
	return enif_raise_exception(env, ATOM(arg3));

    if (!get_symbol(env, argv[1], &name, &index))
	return enif_raise_exception(env, ATOM(arg1));

    if (vif_get_lit_list(env, vp, argv[2], &len, NULL)) {
	STK_BEGIN(lit_t, lit, len) {
	    if (!vif_get_lit_list(env, vp, argv[2], &len, lit)) {
		r = enif_make_badarg(env);
		STK_LEAVE(lit);
	    }
	    r = add_symbol(env,vp,&name,&index,lit,len,argv[3],false);
	} STK_END(lit);
    }
    else if (vif_get_lit(env, vp, argv[2], &l)) {
	r = add_symbol(env,vp,&name,&index,&l,1,argv[3],true);
    }
    else
	r = enif_raise_exception(env, ATOM(arg2));
    enif_release_binary(&index);
    return r;
}

static int symbol_delete(varp_t* vp, symbol_t* sp)
{
    int tab = sp->tab;
    int slot = symbol_slot(sp, dynvar_size(vp->symstack[tab].symtab));
    int i;
    size_t n;
    
    dlist_remove(&vp->symstack[tab].symtab[slot], sp);
    VARP_FREE(sp->name);
    VARP_FREE(sp->index);

    n = dynvar_size(sp->lit);
    for (i = 0; i < (int)n; i++) {
	if (sref_del(vp, sp->lit[i], sp, i) < 0)
	    return -1;
    }
    dynvar_clear(sp->lit);
    obj_free(&vp->sym_allocator, sp);
    vp->symstack[tab].snum--;
    return 0;
}

// varc:del_symbol(Vp:varc(), {Name, Index}) -> ok
static ERL_NIF_TERM varp_del_symbol(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    ErlNifBinary name;
    ErlNifBinary index;
    uint32_t hvalue;
    symbol_t* sp;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);

    if (!get_symbol(env, argv[1], &name, &index))
	return enif_raise_exception(env, ATOM(arg1));
    if (vp->opt.icase) 
	hvalue = djb_ihash(name.data, name.size);
    else
	hvalue = djb_hash(name.data, name.size);
    hvalue = djb_hash_update(hvalue, index.data, index.size);    

    sp = symbol_lookup(vp, &name, &index, hvalue, NULL);
    enif_release_binary(&index);
    
    if (sp != NULL) {
	if (symbol_delete(vp, sp) < 0)
	    return enif_make_badarg(env);
	return enif_make_ok(env);
    }
    return enif_make_boolean(env, false);
}

// varc:find_symbol(Vp:varc(),symbol()) -> false | {<type>,lit() | [lit()]}
// FIXME: allow find in specific symbol table not only the top
//  and possible search all symbol tables alt
//  from top to bottom or bottom to top?
static ERL_NIF_TERM varp_find_symbol(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    ErlNifBinary name;
    ErlNifBinary index;
    uint32_t hvalue;
    symbol_t* sp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);

    if (!get_symbol(env, argv[1], &name, &index))
	return enif_raise_exception(env, ATOM(arg1));
    if (vp->opt.icase) 
	hvalue = djb_ihash(name.data, name.size);
    else
	hvalue = djb_hash(name.data, name.size);    
    hvalue = djb_hash_update(hvalue, index.data, index.size);    

    sp = symbol_lookup(vp, &name, &index, hvalue, NULL);
    enif_release_binary(&index);
    
    if (sp != NULL) {
	ERL_NIF_TERM r = ATOM(undefined);
	if (sp->lit) {
	    size_t n = dynvar_size(sp->lit);
	    if ((n == 1) && sp->is_scalar)
		return enif_make_tuple2(env, sp->type,
					external_l(env, sp->lit[0]));
	    STK_BEGIN(ERL_NIF_TERM, element, n) {
		int i;
		for (i = 0; i < (int)n; i++)
		    element[i] = external_l(env, sp->lit[i]);
		r = enif_make_tuple2(env, sp->type,
				     enif_make_list_from_array(env,element,n));
	    } STK_END0(element);
	}
	return r;
    }
    return enif_make_boolean(env, false);
}

// varc:first_symbol(Vp:varc()) -> symbol()|false
// FIXME: allow scan over specific symbol tables not only the top
static ERL_NIF_TERM varp_first_symbol(ErlNifEnv* env, int argc,
				      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    int top;
    varp_t* vp;
    int slot;
    size_t n;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);
    top = vp->symtop;
    if (vp->symstack[top].snum == 0)
	return enif_make_boolean(env, false);
    slot = 0;
    n = dynvar_size(vp->symstack[top].symtab);
    while((slot < (int)n) &&
	  (dlist_length(&vp->symstack[top].symtab[slot]) == 0))
	slot++;
    if (slot >= (int)n)
	return enif_make_boolean(env, false);
    return symbol_term(env, dlist_first(&vp->symstack[top].symtab[slot]));
}

// varc:next_symbol(Vp:varc()|symbol()) -> symbol()|false
static ERL_NIF_TERM varp_next_symbol(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    int top;
    varp_t* vp;
    ErlNifBinary name;
    ErlNifBinary index;
    uint32_t hvalue;    
    symbol_t* sp;
    int slot;
    size_t n;

    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);

    if (!get_symbol(env, argv[1], &name, &index))
	return enif_raise_exception(env, ATOM(arg1));
    if (vp->opt.icase) 
	hvalue = djb_ihash(name.data, name.size);
    else
	hvalue = djb_hash(name.data, name.size);        
    hvalue = djb_hash_update(hvalue, index.data, index.size);    
    
    top = vp->symtop;

    sp = symbol_lookup(vp, &name, &index, hvalue, &slot);    
    enif_release_binary(&index);

    if (sp != NULL) {
	if ((sp = dlist_next(sp)) == NULL) {
	    slot++;
	    n = dynvar_size(vp->symstack[top].symtab);

	    while((slot < (int)n) && (dlist_length(&vp->symstack[top].symtab[slot]) == 0))
		slot++;
	    if (slot >= (int)n)
		return enif_make_boolean(env, false);
	    sp = dlist_first(&vp->symstack[top].symtab[slot]);
	}
	return symbol_term(env, sp);
    }
    return enif_make_boolean(env, false);    
}

static ERL_NIF_TERM varp_push_symbols(ErlNifEnv* env, int argc,
				      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);
    if (vp->symtop >= MAX_NUM_SYMSTACKS)
	return enif_raise_exception(env, ATOM(system_limit));
    vp->symtop++;
    return enif_make_ok(env);
}

static ERL_NIF_TERM varp_pop_symbols(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int i,j;
    size_t size;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);
    if (vp->symtop <= 0)
	return enif_raise_exception(env, ATOM(symbol)); // fixme
    i = vp->symtop;
    size = dynvar_size(vp->symstack[i].symtab);
    for (j = 0; j < (int)size; j++)
	symtab_slot_cleanup(vp, &vp->symstack[i].symtab[j]);
    dynvar_set_capacity(vp->symstack[i].symtab, 0);
    vp->symstack[i].snum = 0;
    vp->symtop--;
    return enif_make_ok(env);
}


// get variable info
static ERL_NIF_TERM varp_variable_info(ErlNifEnv* env, int argc,
				       const ERL_NIF_TERM argv[])
{
    nif_ctx_t* ctx = (nif_ctx_t*) enif_priv_data(env);    
    UNUSED(argc);
    varp_t* vp;
    variable_t* var;
    int vinfo;
    ERL_NIF_TERM key;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_variable(env, vp, argv[1], &var))
	return enif_raise_exception(env, ATOM(variable));
    if (!get_key(env, argv[2], &key))
	return enif_raise_exception(env, ATOM(arg2));

    if ((vinfo = lookup_atom(ctx->varinfo_hash, VARINFO_HASH_SIZE, key)) < 0) {
	return enif_raise_exception(env, ATOM(arg2));
    } 

    switch(vinfo) {
    case VARINFO_IMPLICATION: {
	varlev_t* vlp = &vp->var_lev[var->ix];
	return enif_make_tuple2(env,
				make_cix(env, vlp->implication_clause),
				enif_make_int(env, vlp->level));
    }
    case VARINFO_IMPLICATION_CLAUSE: {
	varlev_t* vlp = &vp->var_lev[var->ix];
	return make_cix(env, vlp->implication_clause);
    }
    case VARINFO_LEVEL: {
	varlev_t* vlp = &vp->var_lev[var->ix];
	return enif_make_int(env, vlp->level);
    }
    case VARINFO_PHASE: {
	switch(vp->var_lev[var->ix].phase) {
	case I_TRUE: return enif_make_int(env, 1);
	case I_FALSE: return enif_make_int(env, -1);
	default: return enif_make_undefined(env);
	}
    }
    case VARINFO_IS_ATOM: {
	lit_t xl = MAKE_LIT(var->ix, 0);
	return enif_make_boolean(env, is_marked(vp, xl, VAR_ATOM));
    }
    case VARINFO_IS_USED: {
	lit_t xl = MAKE_LIT(var->ix, 0);	
	return enif_make_boolean(env, is_marked(vp, xl, VAR_USED));
    }
    case VARINFO_DEGREE: {
	if (vp->opt.xref)
	    return enif_make_uint(env,
				  dynarray_size(var->lit[0].xref)+
				  dynarray_size(var->lit[1].xref));
	else
	    return enif_make_undefined(env);
    }
    case VARINFO_SYMBOL: {
	// a substituted variable keeps its own names
	variable_t* var0;
	literal_t* lp;
	if (!vif_get_v(env, vp, argv[1], &var0))
	    return enif_raise_exception(env, ATOM(variable));
	lp = &var0->lit[LIT_POS];
	size_t n = dynarray_size(lp->sref);
	ERL_NIF_TERM list = enif_make_list(env, 0);
	int i;
	
	for (i = 0; i < (int)n; i++) {
	    sref_t* sr = dynarray_element(lp->sref, i);
	    symbol_t* sp = sr->sp;
	    size_t nn = dynvar_size(sp->lit);
	    ERL_NIF_TERM term = symbol_term(env, sp);
	    term = enif_make_tuple4(env,term,sp->type,
				    enif_make_uint(env,nn),
				    enif_make_uint(env,sr->pos));
	    list = enif_make_list_cell(env, term, list);
	}
	
	lp = &var->lit[LIT_NEG];
	n = dynarray_size(lp->sref);
	
	for (i = 0; i < (int)n; i++) {
	    sref_t* sr = dynarray_element(lp->sref, i);
	    symbol_t* sp = sr->sp;
	    size_t nn = dynvar_size(sp->lit);
	    ERL_NIF_TERM term = symbol_term(env, sp);
	    term = enif_make_tuple4(env,term,sp->type,
				    enif_make_uint(env,nn),
				    enif_make_uint(env,sr->pos));
	    list = enif_make_list_cell(env, term, list);
	}
	return list;
    }
    default:
	return enif_make_badarg(env);
    }
}

// get literal info
static ERL_NIF_TERM varp_literal_info(ErlNifEnv* env, int argc,
				      const ERL_NIF_TERM argv[])
{
    nif_ctx_t* ctx = (nif_ctx_t*) enif_priv_data(env);
    UNUSED(argc);
    varp_t* vp;
    lit_t xl;
    int linfo;
    ERL_NIF_TERM key;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xl))
	return enif_make_badarg(env);

    if (!get_key(env, argv[2], &key))
	return enif_raise_exception(env, ATOM(arg2));

    if ((linfo = lookup_atom(ctx->litinfo_hash, LITINFO_HASH_SIZE, key)) < 0) {
	return enif_raise_exception(env, ATOM(arg2));
    } 
    
    switch(linfo) {
    case LITINFO_MARK:
	return enif_make_int(env, lit_markb(vp, xl));
    case LITINFO_INQUEUE:
	return enif_make_boolean(env, lqueue_member(vp, xl) >= 0);
    case LITINFO_DEGREE: {
	if (vp->opt.xref) {
	    literal_t* lp = l2ll(vp, xl);    
	    return enif_make_uint(env, dynarray_size(lp->xref));
	}
	else
	    return enif_make_undefined(env);
    }
    case LITINFO_XREF: {
	if (!vp->opt.xref)
	    return ATOM(undefined);
	else {
	    ERL_NIF_TERM r;
	    literal_t* lp = l2ll(vp, xl);	    
	    size_t n = dynarray_size(lp->xref);
	    cix_t* xptr = dynarray_element(lp->xref, 0);
	    int i;
	    STK_BEGIN(ERL_NIF_TERM, element, n) {
		for (i = 0; i < (int)n; i++) {
		    element[i] = enif_make_uint(env,xptr[i]);
		}
		r = enif_make_list_from_array(env, element, n);
	    } STK_END0(element);
	    return r;
	}
    }
    case LITINFO_SYMBOL: {
	ERL_NIF_TERM list = enif_make_list(env, 0);
	literal_t* lp = l2ll(vp, xl);
	size_t n = dynarray_size(lp->sref);
	int i;
	
	for (i = 0; i < (int)n; i++) {
	    sref_t* sr = dynarray_element(lp->sref, i);
	    symbol_t* sp = sr->sp;
	    ERL_NIF_TERM term = symbol_term(env, sp);
	    size_t nn = dynvar_size(sp->lit);
	    term = enif_make_tuple4(env,term,sp->type,
				    enif_make_uint(env,nn),
				    enif_make_uint(env,sr->pos));
	    list = enif_make_list_cell(env, term, list);
	}
	return list;
    }
    default:
	return enif_make_badarg(env);
    }
}

void dump_order(char* label, varp_t* vp)
{
    int vn = (int)dynvar_size(vp->var_map);
    variable_t* var;

    enif_fprintf(stdout, "dump_order %s: |order-list|=%d,#num=%d,#bound=%d,#subst=%d,#unbound=%d\r\n",
		 label, cdlist_length(&vp->order_list),
		 vn-1, get_num_bound(vp), vp->num_subst,
		 (vn-1) - get_num_bound(vp));
    var = cdlist_first(&vp->order_list);
    while(var != NULL) {
	char* nmark = (var == vp->top) ? "*" : "";
	enif_fprintf(stdout, "[o=%.2f]%s%s=%s ",
		     var->link.order,
		     nmark,
		     format_lit(vp, vindex_l(vp, phase_export(vp,var))),
		     format_ival(get_vv(vp,var))
	    );
	var = cdlist_next(var);
    }
    enif_fprintf(stdout, "\r\n");
}

#ifdef ASSERTIONS
static bool_t valid_order(varp_t* vp)
{
    variable_t* var;
    variable_t* prev;
    bool_t first_unbound = false;
    bool_t result = true;

    if (vp->top != NULL) {
	if (variable_is_bound(vp, vp->top)) {
	    if ((dynvar_size(vp->var_map)-1) !=  get_num_bound(vp))
		enif_fprintf(stdout, "TOP is BOUND\r\n");
	}
    }
    prev = NULL;
    var = cdlist_first(&vp->order_list);
    while(var != NULL) {
	if ((prev != NULL) && !cdlist_is_after(var, prev)) {
	    enif_fprintf(stdout, "variable %s @%d is not ordered correct!\r\n",
			 format_variable(var),
			 vp->var_lev[var->ix]);
	    dump_order("valid", vp);
	    return false;
	}
	if (!first_unbound && !variable_is_bound(vp, var)) {
	    first_unbound = true;
	    if ((vp->top != NULL) &&
		(var != vp->top) &&
		!cdlist_is_after(var, vp->top)) {
		enif_fprintf(stdout, "top is set incorrect!\r\n");
		dump_order("valid", vp);
		result = false;
	    }
	}
	prev = var;
	var = cdlist_next(var);
    }
    return result;
}
#endif

#ifdef VALIDATE_MODEL
static bool_t valid_model(varp_t* vp)
{
    variable_t* var;

    var = cdlist_first(&vp->order_list);
    while(var != NULL) {
	if (!variable_is_bound(vp, var)) {
	    enif_fprintf(stdout, "variable %s @%d not bound!\r\n",
			 format_variable(var), var->level);
	    return false;
	}
	var = cdlist_next(var);
    }
    return true;
}
#endif


// get next unbound literal in current sort order
static ERL_NIF_TERM varp_next_unbound(ErlNifEnv* env, int argc,
				      const ERL_NIF_TERM argv[])
{
    varp_t* vp;
    int i;

    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);

    if (argc == 1) {
	if ((i = next_unbound(vp)) != 0) {
#if defined(DEBUG_ORDER)
	    enif_fprintf(stdout, "next_unbound=%s@%d\r\n",
			 format_lit(vp, vindex_l(vp, i)), vp->level);
#endif
	    return enif_make_int(env, i);
	}
#ifdef VALIDATE_MODEL
	ASSERT(valid_model(vp));
#endif
    }
    else if (argc == 2) {
	variable_t* var;
	int xi;
	if (enif_get_int(env, argv[1], &xi) && (xi == 0)) {
	    if (vp->top == NULL)
		return enif_make_boolean(env, false);
	    else
		return enif_make_int(env, vp->top->ix);
	}
	else if (!vif_get_variable(env, vp, argv[1], &var))
	    return enif_raise_exception(env, ATOM(variable));
	if ((i = next_unbound_after(vp, var)) != 0) {
#if defined(DEBUG_ORDER)
	    enif_fprintf(stdout, "next_unbound=%s\r\n",
			 format_lit(vp, vindex_l(vp, i)));
#endif
	    return enif_make_int(env, i);
	}
    }
    return enif_make_boolean(env, false);
}

typedef enum {
    ORDER_UNDEFINED = 0,
    ORDER_IDENTITY  = 1,    // "input" order
    ORDER_RANDOM    = 2,    // "random" order
    ORDER_DEGREE    = 3,    // order according to occurence
    ORDER_RANK      = 4,    // 1/n1+...1/nk where ni is size of clause i
    ORDER_ACTIVITY   = 5,    // order according to conflict activity
} order_type_t;

typedef enum {
    ORDER_ASCEND     = 0,    // ascending order
    ORDER_DESCEND    = 1,    // descending order
    ORDER_INTERLEAVE = 2     // ascending, then woven from both ends
} order_dir_t;

#ifdef DEBUG_ORDER
static const char* order_name[] = {
    [ORDER_UNDEFINED] = "undefined",
    [ORDER_IDENTITY] = "identity",
    [ORDER_RANDOM] = "random",
    [ORDER_DEGREE] = "degree",
    [ORDER_RANK] = "rank",
    [ORDER_ACTIVITY] = "activity",
};

static const char order_dir_char[] = {
    [ORDER_ASCEND] = '+',
    [ORDER_DESCEND] = '-',
    [ORDER_INTERLEAVE] = '='
};

#endif

// setup current degree for all literals in pkey/nkey
static void order_degree(varp_t* vp, float* pkey, float* nkey, int vn)
{
    int i, si;
    int vmax = vn;
    int vmin = -vmax;

    memset(pkey, 0, sizeof(float)*vn);
    memset(nkey, 0, sizeof(float)*vn);

    for (si = 0; si < NUM_CSET; si++) {
	int n = (int)dynvec_size(vp->clauseset,si);
	clause_t** cm = vp->clauseset[si];
	for (i = 0; i < n; i++) {
	    clause_t* cp = cm[i];
	    if (cp != NULL) {
		int n = cp->size;
		if (n > 0) {
		    int j;
		    for (j = 0; j < n; j++) {
			int x = export_l(cp->lit[j]);
			if ((x > 0) && (x < vmax))
			    pkey[x] += 1.0;
			else if ((x < 0) && (x > vmin))
			    nkey[-x] += 1.0;
		    }
		}
	    }
	}
    }
}

// scan through all variables and calculate the "rank"
// foreach literal calculate Rj = Sum(1/Ni) where ni is the
// size of the clause that the literal Lj is a member
static void order_rank(varp_t* vp, float* pkey, float* nkey, int vn)
{
    int i, si;
    int vmax = vn;
    int vmin = -vmax;

    memset(pkey, 0, sizeof(float)*vn);
    memset(nkey, 0, sizeof(float)*vn);

    for (si = 0; si < NUM_CSET; si++) {
	int n = (int)dynvec_size(vp->clauseset,si);
	clause_t** cm = vp->clauseset[si];
	for (i = 0; i < n; i++) {
	    clause_t* cp = cm[i];
	    if (cp != NULL) {
		int n = cp->size;
		if (n > 0) {
		    int j;
		    float r = 1/(float)n;
		    for (j = 0; j < n; j++) {
			int x = export_l(cp->lit[j]);
			if ((x > 0) && (x < vmax))
			    pkey[x] += r;
			else if ((x < 0) && (x > vmin))
			    nkey[-x] += r;
		    }
		}
	    }
	}
    }
}

static void order_identity(varp_t* vp, float* pkey, float* nkey, int vn)
{
    UNUSED(vp);
    int i;

    pkey[0] = nkey[0] = 0.0;
    for (i = 1; i < vn; i++) {
	pkey[i] = (float) i + 0.1;  // make the positive side "win"
	nkey[i] = (float) i;
    }
}

static void order_random(varp_t* vp, float* pkey, float* nkey, int vn)
{
    int i;
    pkey[0] = nkey[0] = 0.0;
    for (i = 1; i < vn; i++) {
	float v1 = arc4_random_uniform(&vp->as, 0x7fffff) / (float)0x7fffff;
	float v2 = arc4_random_uniform(&vp->as, 0x7fffff) / (float)0x7fffff;
	pkey[i] = v1;
	nkey[i] = v2;
    }
}

static void order_undefined(varp_t* vp, float* pkey, float* nkey, int vn)
{
    UNUSED(vp);
    memset(pkey, 0, sizeof(float)*vn);
    memset(nkey, 0, sizeof(float)*vn);
}

// this is INSANE!!!
#if defined(__ANDROID__)
// define qsort_r the gnu way

static _Thread_local struct
{
    int (*compar)(const void *, const void *, void *);
    void *arg;
} qsort_state;

static int qsort_compar_wrapper(const void *a, const void *b)
{
    return qsort_state.compar(a, b, qsort_state.arg);
}

void qsort_r(void *base, size_t nmemb, size_t size,
	     int (*compar)(const void *, const void *, void *),
	     void *arg)
{
    int (*saved_compar)(const void *, const void *, void *) = qsort_state.compar;
    void *saved_arg = qsort_state.arg;
    qsort_state.compar = compar;
    qsort_state.arg = arg;
    qsort(base, nmemb, size, qsort_compar_wrapper);
    qsort_state.compar = saved_compar;
    qsort_state.arg = saved_arg;
}

#endif

#if defined(_GNU_SOURCE)
#define QSORT(base,nmemb,size,compar,arg) \
    qsort_r((base),(nmemb),(size),(compar),(arg))
#define QSORT_ARGS(a,b,arg) (a, b, arg)
#elif defined(__WIN32__) || defined(_WIN32)
#define QSORT(base,nmemb,size,compar,arg) \
    qsort_s((base),(nmemb),(size),(compar),(arg))
#define QSORT_ARGS(a,b,arg) (arg, a, b)
#elif defined(__APPLE__)
#define QSORT(base,nmemb,size,compar,arg) \
    qsort_r((base),(nmemb),(size),(arg),(compar))
#define QSORT_ARGS(a,b,arg) (arg, a, b)
#endif

typedef struct _sort_param_t
{
    float* pkey[2];
    float* nkey[2];
    int* sort_key;
} sort_param_t;

static int cmpk(sort_param_t* kp, int ai, int bi, int k)
{
    float a = MAX(kp->pkey[k][ai],kp->nkey[k][ai]);
    float b = MAX(kp->pkey[k][bi],kp->nkey[k][bi]);
    if (a < b) return -1;
    else if (a > b) return 1;
    return 0;
}

static int cmp_keys QSORT_ARGS(const void* a, const void* b,void* arg)
{
    sort_param_t* kp = (sort_param_t*) arg;
    int k1 = kp->sort_key[0];
    int k2 = kp->sort_key[1];
    int ai = *((int*)a);
    int bi = *((int*)b);
    int r = 0;

    // k1=0 means key[k1] is undefined, k2=0 means key[k2] is undefined
    if (k1 > 0) {
	if ((r = cmpk(kp,ai,bi,k1-1)) != 0)
	    return r;
    }
    else if (k1 < 0) {
	if ((r = cmpk(kp,bi,ai,(-k1)-1)) != 0)
	    return r;
    }
    if (k2 > 0)
	r = cmpk(kp,ai,bi,k2-1);
    else if (k2 < 0)
	r = cmpk(kp,bi,ai,(-k2)-1);
    return r;
}

static int vif_get_order(ErlNifEnv* env, ERL_NIF_TERM arg,
			 order_type_t* orderp, order_dir_t* dirp)
{
    nif_ctx_t* ctx = (nif_ctx_t*) enif_priv_data(env);
    int ord;
    ERL_NIF_TERM key;

    if (!get_key(env, arg, &key))
	return 0;
    if ((ord = lookup_atom(ctx->ord_hash, ORD_HASH_SIZE, key)) < 0)
	return 0;
    switch(ord) {
    case ORD_UNDEFINED:	*orderp=ORDER_UNDEFINED; *dirp=ORDER_DESCEND; break;
    case ORD_IDENTITY: *orderp=ORDER_IDENTITY; *dirp=ORDER_ASCEND; break;
    case ORD_P_IDENTITY: *orderp=ORDER_IDENTITY; *dirp=ORDER_ASCEND; break;
    case ORD_N_IDENTITY: *orderp=ORDER_IDENTITY; *dirp=ORDER_DESCEND; break;
    case ORD_E_IDENTITY: *orderp=ORDER_IDENTITY;*dirp=ORDER_INTERLEAVE; break;
    case ORD_RANDOM: *orderp=ORDER_RANDOM; *dirp=ORDER_DESCEND; break;
    case ORD_P_RANDOM: *orderp=ORDER_RANDOM; *dirp=ORDER_ASCEND; break;
    case ORD_N_RANDOM: *orderp=ORDER_RANDOM;*dirp=ORDER_DESCEND; break;
    case ORD_E_RANDOM: *orderp=ORDER_RANDOM; *dirp=ORDER_INTERLEAVE; break;
    case ORD_DEGREE: *orderp=ORDER_DEGREE; *dirp=ORDER_DESCEND; break;
    case ORD_P_DEGREE: *orderp=ORDER_DEGREE; *dirp=ORDER_ASCEND; break;
    case ORD_N_DEGREE: *orderp=ORDER_DEGREE; *dirp=ORDER_DESCEND; break;
    case ORD_E_DEGREE: *orderp=ORDER_DEGREE; *dirp=ORDER_INTERLEAVE; break;
    case ORD_RANK: *orderp= ORDER_RANK; *dirp=ORDER_DESCEND; break;
    case ORD_P_RANK: *orderp=ORDER_RANK; *dirp=ORDER_ASCEND; break;
    case ORD_N_RANK: *orderp=ORDER_RANK; *dirp=ORDER_DESCEND; break;
    case ORD_E_RANK: *orderp=ORDER_RANK; *dirp=ORDER_INTERLEAVE; break;
    default:
	return 0;
    }
    return 1;
}

// weave the sorted variables from both ends: 1,2,3,4,5 => 1,5,2,4,3
// so that the search attacks the order from the top and the bottom
static void order_interleave(int* map, int m)
{
    int i, lo = 0, hi = m-1;
    int* tmp = enif_alloc(sizeof(int)*m);
    if (tmp == NULL) return;
    for (i = 0; i < m; i++)
	tmp[i] = (i & 1) ? map[hi--] : map[lo++];
    memcpy(map, tmp, sizeof(int)*m);
    enif_free(tmp);
}

static ERL_NIF_TERM varp_order_sort(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    uint64_t arg = 0;
    int i, m, n;
    order_type_t order[2];
    order_dir_t dir[2];
    int r = 0;

    order[0] = order[1] = ORDER_UNDEFINED;
    dir[0] = dir[1] = ORDER_DESCEND;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);
    if (!vif_get_order(env, argv[1], &order[0], &dir[0]))
	return enif_make_badarg(env);
    if (argc == 3) { // (key1,key2)  OR (key,arg)
	if (!vif_get_order(env, argv[2], &order[1], &dir[1])) {
	    if (!enif_get_uint64(env, argv[2], &arg))
		return enif_make_badarg(env);
	}
    }
    else if (argc == 4) { // (key1,key2,arg)
	if (!vif_get_order(env, argv[2], &order[1], &dir[1]))
	    return enif_make_badarg(env);
	if (!enif_get_uint64(env, argv[3], &arg))
	    return enif_make_badarg(env);
    }
    if (vp->level != 0)
	return enif_raise_exception(env, ATOM(level));

    if ((order[0] == ORDER_RANDOM) || (order[1] == ORDER_RANDOM)) {
	varp_set_seed(vp, arg);
    }
    // order undefined,x  ==  x
    if (order[0] == ORDER_UNDEFINED) {
	order[0] = order[1];
	dir[0]   = dir[1];
	order[1] = ORDER_UNDEFINED;
	dir[1]   = ORDER_DESCEND;
    }
    // order x,x == x
    if (order[0] == order[1]) {
	order[1] = ORDER_UNDEFINED;
	dir[1]   = ORDER_DESCEND;
    }

    n = (int)dynvar_size(vp->var_map);

    STK_BEGIN(float, nkey1, n) {
    STK_BEGIN(float, nkey2, n) {
    STK_BEGIN(float, pkey1, n) {
    STK_BEGIN(float, pkey2, n) {
    STK_BEGIN(int, sort_map, n) {
	float* nkey[2];
	float* pkey[2];
	int sort_key[2]; // sort order -1,-2,1,2 (0=not used)

	nkey[0] = nkey1; nkey[1] = nkey2;
	pkey[0] = pkey1; pkey[1] = pkey2;

	DBG_ORDER("order[0] = %c%s, order[1]=%c%s\r\n",
		  order_dir_char[dir[0]], order_name[order[0]],
		  order_dir_char[dir[1]], order_name[order[1]]);
	       
	for (i = 1; i < 3; i++) {
	    int k = i;
	    switch(order[i-1]) {
	    case ORDER_UNDEFINED:
		order_undefined(vp, pkey[k-1], nkey[k-1], n);
		k = 0; // NOTE k=0!
		break;
	    case ORDER_IDENTITY:
		order_identity(vp, pkey[k-1], nkey[k-1], n);
		break;
	    case ORDER_RANDOM:
		order_random(vp, pkey[k-1], nkey[k-1], n);
		break;
	    case ORDER_DEGREE:
		order_degree(vp, pkey[k-1], nkey[k-1], n);
		break;
	    case ORDER_RANK:
		order_rank(vp, pkey[k-1], nkey[k-1], n);
		break;
	    default:
		r = -1;
		STK_LEAVE(sort_map);
	    }
	    if (dir[i-1] == ORDER_DESCEND)
		k = -k;
	    sort_key[i-1] = k;
	}

	// install unbound variables
	m = 0;
	for (i = 1; i < n; i++) {
	    if (!variable_is_bound(vp, vp->var_map[i]))
		sort_map[m++] = i;
	}

	cdlist_init(&vp->order_list);
	vp->top = NULL;   // make sure we do not point on moved variables

	// sort unbound variables according to sort_keys
	if (m > 0) {
	    int i;
	    int k1, k2;
	    sort_param_t kp;

	    kp.pkey[0] = pkey[0];
	    kp.pkey[1] = pkey[1];
	    kp.nkey[0] = nkey[0];
	    kp.nkey[1] = nkey[1];
	    kp.sort_key = sort_key;

	    QSORT(sort_map, m, sizeof(int), cmp_keys, &kp);
	    // '=' on the first key: the ascending order woven from both
	    // ends; on the second key it only breaks ties, ascending
	    if (dir[0] == ORDER_INTERLEAVE)
		order_interleave(sort_map, m);
	    // setup variable phases & order
	    k1 = sort_key[0];
	    k2 = sort_key[1];
	    
	    for (i = 0; i < m; i++) {
		int j = sort_map[i];
		variable_t* var = vp->var_map[j];
		float r = 0.0;
		// select positive or negative literal
		if (k1 > 0)
		    r = pkey[k1-1][j] - nkey[k1-1][j];
		else if (k1 < 0)
		    r = pkey[-k1-1][j] - nkey[-k1-1][j];
		if ((k2 != 0) && (fabs(r) < EPSILON)) {
		    if (k2 > 0)
			r = pkey[k2-1][j] - nkey[k2-1][j];
		    else /* if (k2 < 0) */
			r = pkey[-k2-1][j] - nkey[-k2-1][j];
		}
		vp->var_lev[var->ix].phase = (r >= 0.0) ? I_TRUE : I_FALSE;
		dlist_insert_last(&vp->order_list, var);
	    }
#if defined(DEBUG_ORDER)
	    dump_order("order_sort", vp);
#endif
	}
    } STK_END(sort_map);
    } STK_END0(pkey2);
    } STK_END0(pkey1);
    } STK_END0(nkey2);
    } STK_END0(nkey1);
    if (r < 0)
	return enif_make_badarg(env);
    cdlist_renumber(&vp->order_list);
    vp->heap_dirty = 1;
    heap_reset_activity(vp);
    setup_top(vp);
    ASSERT(valid_order(vp));
    return enif_make_ok(env);
}

static ERL_NIF_TERM varp_order_first(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int len;
    int set_phase = 0;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);
    if (vp->level != 0)
	return enif_raise_exception(env, ATOM(level));
    if (argc >= 3) {
	if (!enif_get_boolean(env, argv[2], &set_phase))
	    return enif_make_badarg(env);
    }

    // vif_load_tlit?
    if (vif_get_lit_list(env, vp, argv[1], &len, NULL)) {
	ERL_NIF_TERM r = enif_make_ok(env);
	STK_BEGIN(lit_t, lit, len) {
	    int i;
	    if (!vif_get_lit_list(env, vp, argv[1], &len, lit)) {
		r = enif_make_badarg(env);
		STK_LEAVE(lit);
	    }
	    // insert all (reversed) first, will produce the correct order!
	    // A bound variable is skipped: at level 0 it stays bound, it
	    // is never decided, and after order_sort it is not in the
	    // list at all (moving it would corrupt the list).
	    for (i = len-1; i >= 0; i--) {
		variable_t* var = var_l(vp, lit[i]);
		if (is_constant_l(vp, lit[i]) || variable_is_bound(vp, var))
		    continue;
		if (!cdlist_is_first(&vp->order_list, var)) {
		    if (set_phase)
			vp->var_lev[INDEX(lit[i])].phase = 
			    is_neg_l(lit[i]) ? I_FALSE : I_TRUE;
		    dlist_remove(&vp->order_list, var);
		    dlist_insert_first(&vp->order_list, var);
		}
	    }
	} STK_END(lit);
	cdlist_renumber(&vp->order_list);
	vp->heap_dirty = 1;
	setup_top(vp);
	ASSERT(valid_order(vp));
	return r;
    }
    return enif_make_badarg(env);
}

static ERL_NIF_TERM varp_order_last(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int len;
    int set_phase = 0;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);
    if (vp->level != 0)
	return enif_raise_exception(env, ATOM(level));
    if (argc >= 3) {
	if (!enif_get_boolean(env, argv[2], &set_phase))
	    return enif_make_badarg(env);
    }

    if (vif_get_lit_list(env, vp, argv[1], &len, NULL)) {
	ERL_NIF_TERM r = enif_make_ok(env);
	STK_BEGIN(lit_t, lit, len) {
	    int i;
	    if (!vif_get_lit_list(env, vp, argv[1], &len, lit)) {
		r = enif_make_badarg(env);
		STK_LEAVE(lit);
	    }
	    for (i = 0; i < (int)len; i++) {
		variable_t* var = var_l(vp, lit[i]);
		if (is_constant_l(vp, lit[i]) || variable_is_bound(vp, var))
		    continue;   // see order_first
		if (!cdlist_is_last(&vp->order_list, var)) {
		    if (set_phase)
			vp->var_lev[INDEX(lit[i])].phase = 
			    is_neg_l(lit[i]) ? I_FALSE : I_TRUE;
		    dlist_remove(&vp->order_list, var);
		    dlist_insert_last(&vp->order_list, var);
		}
	    }
	} STK_END(lit);
	cdlist_renumber(&vp->order_list);
	vp->heap_dirty = 1;
	setup_top(vp);
	ASSERT(valid_order(vp));
	return r;
    }
    return enif_make_badarg(env);
}

static ERL_NIF_TERM varp_level(ErlNifEnv* env, int argc,
			       const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    return enif_make_int(env, vp->level);
}

//
// value(Vp,X) -> true|false|undefined.
//
static ERL_NIF_TERM varp_value(ErlNifEnv* env, int argc,
			     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    lit_t x;
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &x))
	return enif_raise_exception(env, ATOM(literal));
    switch(get_value(vp, x)) {
    case I_TRUE:  return enif_make_boolean(env, true);
    case I_FALSE: return enif_make_boolean(env, false);
    case I_UNDEF: return enif_make_undefined(env);
    case I_BOUND: // substituted: the value is that of the representative
	switch(get_value(vp, resolve_lit(vp, x))) {
	case I_TRUE:  return enif_make_boolean(env, true);
	case I_FALSE: return enif_make_boolean(env, false);
	default: return enif_make_undefined(env);
	}
    default: return enif_make_badarg(env);
    }
}



//
// bound(Vct,X) -> true|false|Y|undefined.
// like value(Vct,X) but also return bound variable
//
static ERL_NIF_TERM varp_bound(ErlNifEnv* env, int argc,
			     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    lit_t xl;
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_l(env, vp, argv[1], &xl))
	return enif_raise_exception(env, ATOM(literal));
    switch(get_value(vp, xl)) {
    case I_TRUE:  return enif_make_boolean(env, true);
    case I_FALSE: return enif_make_boolean(env, false);
    case I_UNDEF: return enif_make_undefined(env);
    case I_BOUND: return make_lit(env, resolve_lit(vp, xl));
    default: return enif_make_badarg(env);
    }
}


static ERL_NIF_TERM varp_implication_clause(ErlNifEnv* env, int argc,
					    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    lit_t xp;
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xp))
	return enif_raise_exception(env, ATOM(literal));
    return make_cix(env, vp->var_lev[INDEX(xp)].implication_clause);
}

static ERL_NIF_TERM varp_implication_level(ErlNifEnv* env, int argc,
					   const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    lit_t xp;    
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xp))
	return enif_raise_exception(env, ATOM(literal));
    return make_cix(env, vp->var_lev[INDEX(xp)].level);    
}

static ERL_NIF_TERM varp_is_variable(ErlNifEnv* env, int argc,
				const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    lit_t xp;
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xp))
	return enif_raise_exception(env, ATOM(variable));
    return enif_make_boolean(env, !is_constant_l(vp, xp));
}

// Get conflicting clause index
static ERL_NIF_TERM varp_conflicting_clause(ErlNifEnv* env, int argc,
					 const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int i;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!enif_get_int(env, argv[1], &i) || (i<0) || (i>vp->num_conflicting))
	return enif_make_badarg(env);
    return make_cix(env, vp->conflicting_clauses[i]);
}

static ERL_NIF_TERM varp_is_bound(ErlNifEnv* env, int argc,
				  const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    variable_t* var;
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_variable(env, vp, argv[1], &var))
	return enif_raise_exception(env, ATOM(variable));
    return enif_make_boolean(env, variable_is_bound(vp, var));
}

static ERL_NIF_TERM varp_is_equal(ErlNifEnv* env, int argc,
				  const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    lit_t xp, yp;
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xp))
	return enif_raise_exception(env, ATOM(literal));
    if (!vif_get_lit(env, vp, argv[2], &yp))
	return enif_raise_exception(env, ATOM(literal));
    return enif_make_boolean(env, (xp == yp));
}

static ERL_NIF_TERM varp_is_used(ErlNifEnv* env, int argc,
				 const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    variable_t* var;
    lit_t xl;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_variable(env, vp, argv[1], &var))
	return enif_raise_exception(env, ATOM(variable));
    xl = MAKE_LIT(var->ix, 0);
    if (argc == 2) {
	return enif_make_boolean(env, is_marked(vp, xl, VAR_USED));
    }
    else {
	int was_used, use;
	if (!enif_get_boolean(env, argv[2], &use))
	    return enif_make_badarg(env);
	was_used = is_marked(vp, xl, VAR_USED);
	if (use && !was_used) {
	    set_marks(vp, xl, VAR_USED);
	    order_move_top(vp, var);
	}
	else if (!use && was_used) {
	    clr_marks(vp, xl, VAR_USED);
	    order_remove(vp, var);
	}
	return enif_make_boolean(env, was_used);
    }
}

static ERL_NIF_TERM varp_is_atom(ErlNifEnv* env, int argc,
				 const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    lit_t xl;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xl))
	return enif_raise_exception(env, ATOM(literal));
    if (argc == 2) {
	return enif_make_boolean(env, lit_is_atom(vp, xl));
    }
    else {
	int was_atom;
	int atom;
	if (!enif_get_boolean(env, argv[2], &atom))
	    return enif_make_badarg(env);
	was_atom = lit_is_atom(vp, xl);
	if (atom)
	    set_marks(vp, L_VAR(xl), VAR_ATOM);
	else
	    clr_marks(vp, L_VAR(xl), VAR_ATOM);
	return enif_make_boolean(env, was_atom);
    }
}

static ERL_NIF_TERM varp_phase(ErlNifEnv* env, int argc,
			       const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    lit_t xl;
    varlev_t* vlp;
    ERL_NIF_TERM r;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xl))
	return enif_raise_exception(env, ATOM(literal));
    vlp = &vp->var_lev[INDEX(xl)];
    switch(vlp->phase) {
    case I_TRUE:  r = enif_make_int(env, 1); break;
    case I_FALSE: r = enif_make_int(env, -1); break;
    default:      r = enif_make_undefined(env); break;
    }
    return r;
}

static ERL_NIF_TERM varp_set_phase(ErlNifEnv* env, int argc,
				   const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    lit_t xl;
    varlev_t* vlp;
    ERL_NIF_TERM r;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xl))
	return enif_raise_exception(env, ATOM(literal));
    vlp = &vp->var_lev[INDEX(xl)];
    switch(vlp->phase) {
    case I_TRUE: r = enif_make_int(env, 1); break;
    case I_FALSE: r = enif_make_int(env, -1); break;
    default: r = enif_make_undefined(env); break;
    }
    vlp->phase = is_neg_l(xl) ? I_FALSE : I_TRUE;
    return r;
}

static int bind_lit(varp_t* vp, lit_t xp, ival_t val)
{
    ival_t v;
    if ((v = get_value(vp, xp)) != I_UNDEF) {
	if (v != val)
	    return 0;
	return 1;
    }
    put_l(vp, xp, val, CLAUSE_NONE, vp->level);
    return 1;
}

static int decide_lit(varp_t* vp, lit_t xp, ival_t val)
{
    int level;
    ival_t v;

    if ((v = get_value(vp, xp)) != I_UNDEF) {
	if (v != val)
	    return 0;
	return 1;
    }
    if ((level=vp->level) > 0) {
	COUNT(vp, DECISION_COUNTER);
	vp->bnd[level].decision = xp;
	vp->bnd[level].value = val;
	vp->bnd[level].t = uSET;
    }
    put_l(vp, xp, val, CLAUSE_NONE, level);
    return 1;
}

static ERL_NIF_TERM varp_decide(ErlNifEnv* env, int argc,
				const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    lit_t xl;
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);    
    if (!vif_get_lit(env, vp, argv[1], &xl))
	return enif_raise_exception(env, ATOM(literal));
    if (!decide_lit(vp, xl, decide_phase(vp, xl)))
	return enif_make_boolean(env, false);
    return enif_make_boolean(env, true);
}

// assume literal: push a level and make the literal its decision,
// so that the search (nbcp) continues below it instead of deciding
// a second variable on the same level.  Used for assumptions.
static ERL_NIF_TERM varp_assume(ErlNifEnv* env, int argc,
				const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    lit_t xl;
    varp_t* vp;
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xl))
	return enif_raise_exception(env, ATOM(literal));
    push_level(vp);
    if (!decide_lit(vp, xl, I_TRUE))
	return enif_make_boolean(env, false);
    return enif_make_boolean(env, true);
}

static ERL_NIF_TERM varp_bind(ErlNifEnv* env, int argc,
			      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    lit_t xp;
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xp))
	return enif_raise_exception(env, ATOM(literal));
    if (!bind_lit(vp, xp, I_TRUE))
	return enif_make_boolean(env, false);
    return enif_make_boolean(env, true);
}

// check if we have a hole at the end
static int clauseset_plug_hole(varp_t* vp, int si, int ix)
{
    clause_t** cm = vp->clauseset[si];
    int h = 0;
    size_t n = dynvec_size(vp->clauseset, si);

    // must be the last index and be cleared
    if ((ix+1 == (int)n) && (cm[ix] == NULL)) {
	h++;
	while(ix && (cm[ix-1] == NULL)) {
	    h++;
	    ix--;
	}
	dynvec_resize(vp->clauseset, si, ix);
    }
    return h;
}

static inline cix_t get_implication(varp_t* vp, lit_t xl)
{
    return vp->var_lev[INDEX(xl)].implication_clause;
}

// The reason xl (a false literal) was implied, as a clause: a rule's
// is built here and goes with release_reason
static inline clause_t* get_implication_clause(varp_t* vp, lit_t xl)
{
    cix_t cix = get_implication(vp, xl);
    return (cix == CLAUSE_NONE) ? NULL : reason_clause(vp, cix, neg_l(xl));
}

// check if (dp - l) is a sub-clause of cp (all literals except l are marked)
// constats (level=0) are ignored, fixme mark all level 0 literals!?
static bool_t is_clause_marked(varp_t* vp, clause_t* dp,
			       lit_t l, markbits_t mark)
{
    int i;

    for (i = 0; i < (int)dp->size; i++) {
	lit_t li = dp->lit[i];
	if (li != l) {
	    if (vp->var_lev[INDEX(li)].level > 0) {
		if (!is_marked(vp, li, mark))
		    return false;
	    }
	}
    }
    return true;
}

//#define DBGM(...) do { fprintf(stderr,__VA_ARGS__); fflush(stderr); } while(0)
#define DBGM(...)

static int rec_clause_mark(varp_t* vp, clause_t* dp, lit_t u, int depth)
{
    int i;
    int all_marked = true;
    size_t size = dp->size;

    DBGM("%srec_clause_mark: %s ", indent(depth), format_lit(vp, u));
    // print_sym_array_nl(vp, dp->lit, dp->size);
    
    for (i = 0; (i < (int)size) && all_marked; i++) {
	lit_t xl = dp->lit[i];
	if (xl == u) { // skip unit literal
	    DBGM("%s%s UNIT (skip)\r\n", indent(depth+1), format_lit(vp, xl));
	}
	else if (is_marked(vp, xl, LIT_MARK1)) {
	    DBGM("%s%s MARKED\r\n", indent(depth+1), format_lit(vp, xl));
	}
	else if (is_marked(vp, xl, LIT_MARK2)) { // already visited
	    int marked = is_marked(vp, xl, LIT_MARKU);
	    DBGM("%s%s VISITED mark=%d\r\n",
		 indent(depth+1), format_lit(vp, xl), marked);
	    all_marked = all_marked && marked;
	}
	else {
	    cix_t  cix;
	    varlev_t* vlp = &vp->var_lev[INDEX(xl)];
	    if (vlp->level == 0) {
		DBGM("%s%s ATOM\r\n", indent(depth+1), format_lit(vp, xl));
		// all_marked = 0;
	    }
	    else if ((cix=vlp->implication_clause) == CLAUSE_NONE) {
		DBGM("%s%s DECISION\r\n", indent(depth+1), format_lit(vp, xl));
		all_marked = 0;
	    }
	    else {
		clause_t* dp1 = reason_clause(vp, cix, neg_l(xl));
		int marked = rec_clause_mark(vp, dp1, neg_l(xl), depth+1);
		release_reason(dp1);
		set_marks(vp, xl, LIT_MARK2);  // mark visited
		if (marked) set_marks(vp, xl, LIT_MARKU); // cache result
		DBGM("%s%s REC (marked=%d)\r\n",
		     indent(depth+1),format_lit(vp,xl), marked);
		COUNT(vp, MARK_COUNTER);
		all_marked = all_marked && marked;
	    }
	}
    }
    DBGM("%s%s: ALL_MARKED=%d\r\n",
	 indent(depth), format_lit(vp, u), all_marked);    
    return all_marked;
}


static ERL_NIF_TERM varp_minimize(ErlNifEnv* env, int argc,
				  const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    cix_t  cix;
    clause_t* cp;
    int i,n;
    minimize_t method = m_none;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_cix(env, vp, argv[1], &cix))
	return enif_make_badarg(env);
    if (argc > 2) {
	if (EQUAL_KEY(env, none, argv[2]))
	    method = m_none;
	else if (EQUAL_KEY(env, local, argv[2]))
	    method = m_local;
	else if (EQUAL_KEY(env, global, argv[2]))
	    method = m_global;
	else if (EQUAL_KEY(env, recursive, argv[2]))
	    method = m_recursive;
	else
	    return enif_make_badarg(env);
    }
    if ((cp = get_clause(vp, cix)) == NULL)
	return enif_make_badarg(env);
    if (GET_SI(cix) != ALPHA)
	return enif_make_badarg(env);

    if ((n = (int)cp->size) == 1)
	return enif_make_int(env, 1);
    if (method == m_none)  // do nothing
	return enif_make_int(env, n);
    
    dynvar_resize(vp->tlit, 0);

    for (i = 0; i < n; i++) {
	DBGM("%s MARK\r\n", format_lit(vp, cp->lit[i]));
	set_marks(vp, cp->lit[i], LIT_MARK1);
    }
    vp->counter[MARK_COUNTER] += n;

    // assume UIP is in position 0
    dynvar_append(vp->tlit, &cp->lit[0]);    

    switch(method) {
    case m_global:
	// forward version
	for (i = 1; i < vp->level; i++) {
	    lit_t* bpv = bindings_at(vp, i);
	    int bsz = vp->bnd[i].size;
	    int j;
	    for (j = 0; j < bsz; j++) {
		lit_t xl = bpv[j];
		varlev_t* vlp = &vp->var_lev[INDEX(xl)];
		// NOTE vlp->level > 0! (since i = level)
		if ((cix = vlp->implication_clause) != CLAUSE_NONE) {
		    lit_t nxl = neg_l(xl);
		    if (!is_marked(vp, nxl, LIT_MARK1)) {
			clause_t* dp = reason_clause(vp, cix, xl);
			if (is_clause_marked(vp, dp, xl, LIT_MARK1)) {
			    set_marks(vp, nxl, LIT_MARK1);
			    COUNT(vp, MARK_COUNTER);
			}
			release_reason(dp);
		    }
		}
	    }
	}
	// pass
    case m_local:
	for (i = 1; i < n; i++) {
	    lit_t xl = cp->lit[i];
	    clause_t* dp;
	    if ((dp = get_implication_clause(vp, xl)) == NULL)
		dynvar_append(vp->tlit, &xl);
	    else {
		if (!is_clause_marked(vp, dp, neg_l(xl), LIT_MARK1))
		    dynvar_append(vp->tlit, &xl);
		release_reason(dp);
	    }
	}
	break;
    case m_recursive:
	for (i = 1; i < n; i++) {
	    lit_t xl = cp->lit[i];
	    clause_t* dp;
	    if ((dp = get_implication_clause(vp, xl)) == NULL)
		dynvar_append(vp->tlit, &xl);
	    else {
		if (!rec_clause_mark(vp, dp, neg_l(xl), 0))
		    dynvar_append(vp->tlit, &xl);
		release_reason(dp);
	    }
	}
	break;
    default:
	break;
    }

    ASSERT(dynvar_size(vp->tlit) > 0);

    // clear marks
    for (i = 0; i < n; i++) {
	clr_marks(vp, cp->lit[i], LIT_MARK1|LIT_MARK2|LIT_MARKU);
    }
    if ((method == m_recursive) || (method == m_global)) {
	for (i = 1; i < vp->level; i++) {
	    lit_t* bpv = bindings_at(vp, i);
	    int bsz = vp->bnd[i].size;
	    int j;
	    for (j = 0; j < bsz; j++) {
		lit_t lit = bpv[j];
		clr_marks(vp, lit, LIT_MARK1|LIT_MARK2|LIT_MARKU);
		clr_marks(vp, neg_l(lit), LIT_MARK1|LIT_MARK2|LIT_MARKU);
	    }
	}
    }

    if (dynvar_size(vp->tlit) < cp->size) {
	size_t size = dynvar_size(vp->tlit);
	uint32_t hvalue;
	cix_t cix;

	hvalue = literal_array_hash(vp, vp->tlit, size);
	if ((cix=clauseset_find(vp,vp->tlit,size,ALPHA,hvalue))!=CLAUSE_NONE) {
	    cix = cp->cix;
	    clause_free(vp, cp);
	    clauseset_plug_hole(vp, ALPHA, GET_IX(cix));
	    return enif_make_undefined(env);  // It is a copy
	}
	memcpy(cp->lit, vp->tlit, size*sizeof(lit_t));
	cp->hvalue = hvalue;
	cp->size = size;       // lsize remember the real size
	// cp->select = (size > 3) ? 3 : size-1;
    }
    return enif_make_int(env, cp->size);
}

static int is_unit_clause(varp_t* vp, clause_t* cp)
{
    long p;
    int  unbound = 0;

    for (p = 0; p < (long)cp->size; p++) {
	lit_t l = cp->lit[p];
	switch(get_value(vp,l)) {
	case I_TRUE:
	    return 0;
	case I_FALSE:
	    break;
	case I_UNDEF:
	    if (unbound) return 0;
	    unbound++;
	    break;
	case I_BOUND:
	    DBG("is_unit_clause: error literal %d bound\r\n",
		export_l(cp->lit[p]));
	    return 0;
	default:
	    break;
	}
    }
    return 1;
}

// (lp0,level0) track the literal that is bounded
// on the latest level, (lp1,level1) the next highest after
// (lp0,level0)
// setup TWL structure for a clause

static inline void clause_watch_insert(varp_t* vp, clause_t* cp)
{
    if (cp->size == 0) {  // monitor: one watch, on an unassigned literal
	watch_push(vp, cp->lit[0], cp, LIT_FALSE);
	return;
    }
    watch_push(vp, cp->lit[0], cp, cp->lit[1]);
    watch_push(vp, cp->lit[1], cp, cp->lit[0]);
}

// insert sort literal level 'l' into la
// while keeping track on position 'p' and literal index 'v'
static void insert_sort2(int l, int p, int la[3], long pa[3])
{
    if (l >= la[0]) {
	la[2] = la[1]; la[1] = la[0]; la[0] = l;
	pa[2] = pa[1]; pa[1] = pa[0]; pa[0] = p;
    }
    else if (l >= la[1]) {
	la[2] = la[1]; la[1] = l;
	pa[2] = pa[1]; pa[1] = p;
    }
    else if (l >= la[2]) {
	la[2] = l;
	pa[2] = p;
    }
}

static inline void swap_lit(lit_t* lit, int p, int q)
{
    lit_t t = lit[p];
    lit[p] = lit[q];
    lit[q] = t;
}

static int clause_watch(varp_t* vp, clause_t* cp)
{
    int la[3];
    long pa[3];
    long p;
    bool_t dead = false;
    int nfalse = 0;
    int lev;

    // fixme: swap in clause literals ?
    la[0] = la[1] = la[2] = -1;
    pa[0] = pa[1] = pa[2] = -1;

    for (p = (int)cp->size-1; p >=0; p--) {
	lit_t l = cp->lit[p];
	switch(get_value(vp,l)) {
	case I_TRUE:
	    dead = true;
	    lev = vp->var_lev[INDEX(l)].level;
	    break;
	case I_FALSE:
	    nfalse++;
	    lev = vp->var_lev[INDEX(l)].level;
	    break;
	case I_UNDEF:
	case I_BOUND:
	default:
	    lev = INT_MAX;
	    break;
	}
	insert_sort2(lev,p,la,pa);
    }

    DBG("size=%u, nfalse=%d,\r\n"
	"la[0]=%d,la[1]=%d,la[2]=%d,\r\n"
	"pa[0]=%ld,pa[1]=%ld,pa[2]=%ld\r\n",
	cp->size, nfalse,
	la[0], la[1], la[2],
	pa[0], pa[1], pa[2]);

    if ((pa[0] < 0) || (pa[1] < 0)) {
	printf("Could not set TWL\r\n");
	return -1;
    }

    swap_lit(cp->lit, 0, pa[0]);
    swap_lit(cp->lit, 1, pa[1]);

    // setup watch
    clause_watch_insert(vp, cp);
    cp->watched = 1;

    if ((la[0] == INT_MAX) && (la[1] != INT_MAX)) {
	if (!dead) {
	    DBG("Set UNIT\r\n");
	    put_l(vp, cp->lit[0], I_TRUE, cp->cix, vp->level);
	}
	return 1;
    }
    if (nfalse == (int)(cp->size)) // currently in conflict!
	return 0;
    return 1;
}

static pos_t xref_find_pix(clause_t* cp, lit_t lit)
{
    int i;
    for (i = 0; i < (int)cp->size; i++) {
	if (cp->lit[i] == lit)
	    return i;
    }
    return -1;
}

static int xref_add(varp_t* vp, clause_t* cp, lit_t lit)
{
    literal_t* lp = l2ll(vp, lit);
    cix_t* xp;

    if (lp->xref == NULL)
	lp->xref = dynarray_empty(vp, sizeof(cix_t));
    if ((xp = dynarray_add(lp->xref)) == NULL)
	return -1;
    *xp = cp->cix;
    return 0;
}

// locate and remove xref link
static inline void xref_del(varp_t* vp, clause_t* cp, lit_t lit)
{
    literal_t* lp = l2ll(vp, lit);
    if (lp->xref != NULL) {
	cix_t* xptr  = dynarray_element(lp->xref,0);
	int xn = (int)dynarray_size(lp->xref);
	int i;

	for (i = 0; i < xn; i++) {
	    if (*xptr == cp->cix) {
		dynarray_delete(lp->xref, i);
		return;
	    }
	    xptr++;
	}
	DBG("xref not found for clause %u\r\n", cp->cix);
    }
}

static int xref_add_clause(varp_t* vp, clause_t* cp)
{
    if (cp != NULL) { // since clauseset may, temporary, have holes!
	long n = (long)cp->size;
	long p;
	for (p = 0; p < n; p++) {
	    if (xref_add(vp, cp, cp->lit[p]) < 0)
		return -1;
	}
    }
    return 0;
}

static void xref_del_clause(varp_t* vp, clause_t* cp)
{
    if (cp != NULL) { // since clauseset may, temporary, have holes!
	long n = (long)cp->size;
	long p;
	for (p = 0; p < n; p++)
	    xref_del(vp, cp, cp->lit[p]);
    }
}

static int clause_link(varp_t* vp, clause_t* cp)
{
    if (vp->opt.xref) {
	if (xref_add_clause(vp, cp) < 0)
	    return -1;
    }
    return clause_watch(vp, cp);
}

static void clause_unlink(varp_t* vp, clause_t* cp)
{
    clause_unwatch(vp, cp);      // remove watched literals
    if (vp->opt.xref)
	xref_del_clause(vp, cp);
}

// link clause and update statistics
static int clause_install(varp_t* vp, clause_t* cp)
{
    int si = GET_SI(cp->cix);
    int r;

    if (si == ALPHA) {
	// do not link clause, do not update statistics,
	// this must be done in move
	r = 1;
    }
    else if ((r = clause_link(vp, cp)) >= 0) {
#ifdef DEBUG_NBCP
	enif_fprintf(stdout, "%sadd: ", indent(vp->level));
	print_sym_clause(vp, "", cp);
#endif
    }
    return r;
}

static int parse_clone_opts(ErlNifEnv* env, ERL_NIF_TERM map,
			    varp_clone_opt_t* opt)
{
    ERL_NIF_TERM key, value;
    ErlNifMapIterator iter;

    if (!enif_map_iterator_create(env, map, &iter, ERL_NIF_MAP_ITERATOR_FIRST))
	return 0;

    while (enif_map_iterator_get_pair(env, &iter, &key, &value)) {
	if (!vif_clone_config(env, key, value, opt)) {
	    enif_map_iterator_destroy(env, &iter);
	    return 0;
	}
	enif_map_iterator_next(env, &iter);
    }
    enif_map_iterator_destroy(env, &iter);
    return 1;
}

static int addopt(varp_t* vp);

// copy (clone) the varp structure (clauses and variables)
// but leave the xref etc for the cloneer to speficy
static ERL_NIF_TERM varp_clone(ErlNifEnv* env, int argc,
			       const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp0;
    varp_t* vp;
    ERL_NIF_TERM varc;
    varp_clone_opt_t opt;
    size_t vsize;
    int si, i;

    DBG("clone varc instance\r\n");

    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp0))
	return enif_make_badarg(env);

    opt.config    = vp0->opt;
    opt.clauseset = (1 << DELTA);
    opt.level     = 0;
    opt.queue     = false;

    if (!parse_clone_opts(env, argv[1], &opt))
	return enif_make_badarg(env);

    if ((opt.level < 0) || (opt.level > vp0->level))
	opt.level = vp0->level;

    if (!(vp = enif_alloc_resource(varp_res, sizeof(varp_t))))
	goto error;
    memset(vp, 0, sizeof(varp_t));

    if (setup(vp, &opt.config) < 0)
	goto error;

    // the clone continues the statistics counters of the original, so
    // a difference against a snapshot of the original is the work done
    // by the clone, and clause stamps stay in the past of its bcp clock
    memcpy(vp->counter, vp0->counter, sizeof(vp->counter));

    // the options set with setopt (print, partial, starexec, ...)
    for (i = 0; i < (int)dynvar_size(vp0->xopt); i++) {
	int j;
	if ((j = addopt(vp)) < 0)
	    goto error;
	vp->xopt[j].key = vp0->xopt[i].key;
	vp->xopt[j].size = vp0->xopt[i].size;
	if ((vp->xopt[j].data = VARP_ALLOC(vp0->xopt[i].size)) == NULL)
	    goto error;
	memcpy(vp->xopt[j].data, vp0->xopt[i].data, vp0->xopt[i].size);
    }

    // setup made slot 0 (the constant), the rest are the variables
    vsize = dynvar_size(vp0->var_map);
    if (add_variables(vp, vsize - dynvar_size(vp->var_map)) < 0)
	goto error;

    for (i = 1; i < (int)vsize; i++) {
	variable_t* var0 = vp0->var_map[i];
	variable_t* var  = vp->var_map[i];
	ival_t v = get_vv(vp0, var0);
	markbits_t mark0;
	int j;

	mark0 = vp0->lit_mark[MAKE_LIT(i,0)];
	vp->lit_mark[MAKE_LIT(i,0)] = mark0 & (VAR_ATOM|VAR_USED);
	var->act = var0->act;
	var->rank = var0->rank;
	vp->var_lev[i].phase = vp0->var_lev[i].phase;

	switch(v) {
	case I_FALSE:
	case I_TRUE:
	    if (vp0->var_lev[var0->ix].level <= opt.level) {
		set_vv(vp, var, v);
		// clause indices are not kept, so a binding has its
		// level but no reason clause in the clone
		vp->var_lev[i].level = vp0->var_lev[i].level;
		vp->var_lev[i].implication_clause = CLAUSE_NONE;
	    }
	    break;
	case I_BOUND:
	    bnd_vv(vp, var);
	    j = export_l(var0->bl);
	    var->bl = vindex_l(vp, j);
	    vp->var_lev[i].level = vp0->var_lev[i].level;
	    vp->var_lev[i].implication_clause = CLAUSE_NONE;
	    vp->num_subst++;
	    break;
	case I_UNDEF:
	default:
	    break;
	}
    }

    // the variable order of the original (order_sort leaves the bound
    // variables out of the list, the clone does the same)
    cdlist_init(&vp->order_list);
    vp->top = NULL;
    {
	variable_t* var0;
	for (var0 = cdlist_first(&vp0->order_list); var0 != NULL;
	     var0 = cdlist_next(var0)) {
	    dlist_insert_last(&vp->order_list, vp->var_map[var0->ix]);
	}
	cdlist_renumber(&vp->order_list);
	setup_top(vp);
	vp->heap_dirty = 1;
    }

    for (i = 0; i < MAX_NUM_SYMSTACKS; i++) {
	if (vp->symstack[i].symtab) {
	    size_t size = dynvar_size(vp0->symstack[i].symtab);
	    int slot;
	    for (slot = 0; slot < (int)size; slot++) {
		symbol_t* sp = dlist_first(&vp0->symstack[i].symtab[slot]);
		while(sp != NULL) {
		    symbol_t* copy = symbol_copy(vp, sp);
		    size_t n = dynvar_size(copy->lit);
		    int i;
		    symbol_insert(vp, copy);
		    for (i = 0; i < (int)n; i++) {
			if (sref_add(vp, copy->lit[i], copy, i) < 0) {
			    return enif_raise_exception(env, ATOM(memory_limit));
			}
		    }
		    sp = dlist_next(sp);
		}
	    }
	}
	vp->symstack[i].snum = vp0->symstack[i].snum;
    }

    if (opt.level >= (int)dynvar_size(vp->bnd))
	resize_levels(vp, dynvar_size(vp0->bnd));

    vp->num_bound = 0;
    for (i = 0; i <= opt.level; i++) {  // clone undo structure
	int m = vp0->bnd[i].size;
	lit_t* srcv = bindings(vp0, &vp0->bnd[i]);
	lit_t* dstv;
	int li = export_l(vp0->bnd[i].decision);
	int j;
	vp->bnd[i].decision = vindex_l(vp, li);
	vp->bnd[i].value = vp0->bnd[i].value;
	vp->bnd[i].t = vp0->bnd[i].t;
	vp->bnd[i].offs = vp0->bnd[i].offs;
	vp->bnd[i].size = m;
	dstv = bindings(vp, &vp->bnd[i]);
	for (j = 0; j < m; j++) {
	    dstv[j] = srcv[j];
	}
	if (i < opt.level)
	    vp->num_bound += m;
    }
    vp->level = opt.level;
    vp->report_index = vp->bnd[0].size; // born with these, do not report them

    // pending propagations: clone them, or start with nothing pending
    if (opt.queue) {
	int i;
	vp->qhead = vp0->qhead;
	dynvar_resize(vp->qs, dynvar_size(vp0->qs));
	for (i = 0; i < vp0->qn; i++) vp->qs[i] = vp0->qs[i];
	vp->qn = vp0->qn;
    }
    else {
	vp->qhead = vp0->bnd[vp0->level].offs + vp0->bnd[vp0->level].size;
	vp->qn = 0;
    }

    for (si = 0; si < NUM_CSET; si++) {
	if (opt.clauseset & (1 << si)) {
	    size_t n = dynvec_size(vp0->clauseset,si);
	    for (i = 0; i < (int)n; i++) {
		clause_t* cp = clause_copy(vp, vp0->clauseset[si][i]);
		if (cp != NULL) {
		    if (clause_insert(vp, si, cp, cp->hvalue) == CLAUSE_NONE)
			goto error;
		    // FIXME clone watch points! if opt.queue!
		    clause_install(vp, cp);
		}
	    }
	}
    }
    if ((opt.clauseset & (1 << DELTA)) && (pb_clone(vp, vp0) < 0))
	goto error;

    varc = enif_make_resource(env,vp);
    enif_release_resource(vp);
    return varc;

error:
    if (vp)
	enif_release_resource(vp);
    return enif_make_badarg(env);
}

int valid_xref(literal_t* xp)
{
    cix_t* xptr = dynarray_element(xp->xref, 0);
    size_t xsize = dynarray_size(xp->xref);

    while(xsize > 1) {
	if (!(xptr[0] < xptr[1]))
	    return 0;
	xptr++;
	xsize--;
    }
    return 1;
}

//
// Substitute one literal for an other
// subst(Vp, X, Y)   apply [X/Y]
// Y is removed and replaced by X  ( Y => X )
//
//  [X/Y]    (A Y B)  =>  (A X B)
//  [!X/Y]   (A Y B)  =>  (A !X B)
//  [X/!Y]   (A Y B)  =>  (A !X B)
//  [!X/!Y]  (A Y B)  =>  (A X B)
//
//  [X/Y]    (A X Y B)  =>  (A X X B)    => (A X f B)
//  [!X/Y]   (A X Y B)  =>  (A X !X B)   => (A X t B)
//  [X/!Y]   (A X Y B)  =>  (A X !X B)   => (A X t B)
//  [!X/!Y]  (A X Y B)  =>  (A X X B)    => (A X f B)
//
//
static void subst_ll(varp_t* vp, lit_t xl, lit_t yl)
{
    literal_t* yp   = l2ll(vp, yl);
    literal_t* xp   = l2ll(vp, xl);
    literal_t* nxp  = l2ll(vp, neg_l(xl));

    cix_t*    xptr = dynarray_element(xp->xref,0);
    size_t    xlen = dynarray_size(xp->xref);

    cix_t*    nxptr = dynarray_element(nxp->xref,0);
    size_t    nxlen = dynarray_size(nxp->xref);

    cix_t*    yptr = dynarray_element(yp->xref,0);
    size_t    ylen = dynarray_size(yp->xref);

    dynarray_t* x1 = dynarray_create(vp, xlen+ylen, sizeof(cix_t));
    cix_t*    x1ptr = dynarray_element(x1,0);
    cix_t*    x1ptr0 = x1ptr;
	
    ASSERT (yp != xp);
    ASSERT(valid_xref(yp));

    DBG("replace %s with %s\r\n",format_lit(vp, yl),format_lit(vp, xl));
    // must set size on x1 otherwise it will zero when shrinking
    dynarray_resize(x1, xlen+ylen);
		 
    // scan and rewrite all y's into x's
    while(ylen--) {
	cix_t   cix = *yptr;
	clause_t* cp = get_clause(vp, cix);
	pos_t   ypix = xref_find_pix(cp, yl);
	int rewatch = 0;

	ASSERT(yl == cp->lit[ypix]);

	// if ((ypix == cp->wl[0].p) || (ypix == cp->wl[1].p)) {
	if ((ypix == 0) || (ypix == 1)) {
	    clause_unwatch(vp, cp);
	    rewatch = 1;
	}

	while(xlen && (*xptr < cix)) {  // step x
	    *x1ptr++ = *xptr++;  // copy reference
	    xlen--;
	}

	while(nxlen && (*nxptr < cix)) { // step !x
	    nxptr++;
	    nxlen--;
	}

	if ( ((xlen==0) || (*xptr > cix)) &&
	     ((nxlen==0) || (*nxptr > cix)) )  { // Y only
	    DBG("clause %d replace Y pos=%d\r\n", cp->cix, ypix);
	    cp->lit[ypix] = xl;
	    cp->hvalue = literal_hash_del(cp->hvalue, yl);
	    cp->hvalue = literal_hash_add(cp->hvalue, xl);
	    if (rewatch) {
		if (clause_watch(vp, cp) <= 0) {
		    ASSERT(0);
		}
	    }
	    *x1ptr++ = *yptr;
	}
	else if ((xlen > 0) && (*xptr == cix)) { // X, Y
	    DBG("clause %d replace X,Y FALSE, pos=%d\r\n", cp->cix, ypix);
	    cp->lit[ypix] = LIT_FALSE; //
	    cp->hvalue = literal_hash_del(cp->hvalue, yl);
	    if (rewatch) {
		if (is_unit_clause(vp, cp)) {
		    // enif_fprintf(stdout, "unit clause in subst(%d,%d)\r\n",
		    // export_l(xl), export_l(yl));
		    // print_clause(vp, "unit", cp);
		    put_l(vp, xl, I_TRUE, cp->cix, vp->level);
		}
		else {
		    if (clause_watch(vp, cp) <= 0) {
			ASSERT(0);
		    }
		}
	    }
	    *x1ptr++ = *xptr++;
	    xlen--;
	}
	else if ((nxlen > 0) && (*nxptr == cix)) { // !X, Y
	    DBG("clause %d replace !X,Y TRUE, pos=%d\r\n", cp->cix, ypix);
	    cp->lit[ypix] = LIT_TRUE;
	    cp->hvalue = literal_hash_del(cp->hvalue, yl);
	    // FIXME: swap away TRUE? (may not be a problem since dead)
	    if (!cp->dead) {
		cp->dead = 1;
		vp->cdead[GET_SI(cp->cix)]++;
	    }
	}
	yptr++;
    }

    while(xlen--)
	*x1ptr++ = *xptr++;
    
    dynarray_resize(x1, x1ptr - x1ptr0);

    dynarray_destroy(vp, xp->xref);
    xp->xref = x1;

    dynarray_destroy(vp, yp->xref);
    yp->xref = NULL;

    ASSERT(valid_xref(xp));
    ASSERT(valid_xref(nxp));
}

// substitue [X/Y] == [X/Y], [!X/!Y]

// 0 when a rule over Y shows the substitution contradicts the formula
static int subst(varp_t* vp, lit_t xl, lit_t yl)
{
    variable_t* y = var_l(vp, yl);
    int r;

    ASSERT(xl != yl);
    ASSERT(get_value(vp, yl) == I_UNDEF);

    vp->num_subst++;
    vp->num_bound++;
    set_max_bound(vp);

    if (get_num_subscribers(vp) > 0)
	log_permanent(vp, xl, yl);

    subst_ll(vp, xl, yl);
    subst_ll(vp, neg_l(xl), neg_l(yl));
    r = pb_subst(vp, xl, yl);

    bnd_vv(vp, y);     // mark Y as bound (to X)
    y->bl = is_neg_l(yl) ? neg_l(xl) : xl;
    return r;
}

static ERL_NIF_TERM varp_subst(ErlNifEnv* env, int argc,
			     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    lit_t xp, yp;
    varp_t* vp;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xp))
	return enif_raise_exception(env, ATOM(literal));
    if (!vif_get_lit(env, vp, argv[2], &yp))
	return enif_raise_exception(env, ATOM(literal));
    if (!vp->opt.xref) // must enable cross reference!
	return enif_raise_exception(env, ATOM(xref));	
    if (vp->level != 0) // only on level 0!
	return enif_raise_exception(env, ATOM(level));

    if (xp == yp)
	return enif_make_boolean(env, true);
    else if (xp == neg_l(yp))
	return enif_make_boolean(env, false);
    else {
	ival_t x, y;

	y = get_value(vp, yp);
	if (I_CONST(y)) {
	    if (!bind_lit(vp, xp, y))
		return enif_make_boolean(env, false);
	    return enif_make_boolean(env, true);
	}
	x = get_value(vp, xp);
	if (I_CONST(x)) {
	    if (!bind_lit(vp, yp, x))
		return enif_make_boolean(env, false);
	    return enif_make_boolean(env, true);	    
	}
	int r;
	vp->caller_env = env;
	r = subst(vp, xp, yp);
	vp->caller_env = NULL;
	return enif_make_boolean(env, r != 0);
    }
}

// return level before the call
static ERL_NIF_TERM varp_push_level(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int level;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    level = push_level(vp);
    return enif_make_int(env, level);
}

// return level after the call
static ERL_NIF_TERM varp_pop_level(ErlNifEnv* env, int argc,
				   const ERL_NIF_TERM argv[])
{
    varp_t* vp;
    int l;
    int level;
    int target;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if ((level = vp->level) <= 0)
	return enif_make_boolean(env, false);
    target = level-1;
    if (argc >= 2) {
	if (!enif_get_int(env, argv[1], &target))
	    return enif_make_badarg(env);
	if (target > level)
	    return enif_make_badarg(env);
    }
    for (l = level; l > target; l--) {
	pop_level(vp);
	unbind_level(vp, l);
	init_level(vp, l);
    }
    return enif_make_int(env, vp->level);
}

static int is_turbo_clause(varp_t* vp, clause_t* cp, lit_t x, lit_t* zp)
{
    lit_t* yp = cp->lit;
    size_t n  = cp->size;

    while(n--) {
	lit_t y = *yp++;
	if ((y != x) && (get_value(vp,y) == I_TRUE)) {
	    *zp = y;
	    return 1;
	}
    }
    return 0;
}

static int bcp_turbo(varp_t* vp, lit_t xp)
{
    literal_t* lp = l2ll(vp, xp);
    cix_t* xptr   = dynarray_element(lp->xref, 0);
    size_t  n     = dynarray_size(lp->xref);
    int r = 1;

#if defined(DEBUG_BCP)
    if (!vp->opt.xref) enif_fprintf(stdout, "turbo without xref!\r\n");
#endif
    if (n == 0)
	return 0;

    STK_BEGIN(lit_t, q, n+1) {
	int j = 1;
	while(n--) {
	    clause_t* cp = get_clause(vp, *xptr);
	    if (cp != NULL) {
		//enif_fprintf(stdout,"turbo check %s\r\n", format_lit(vp, xp));
		//print_lit_array("trubo check", cp->lit, cp->size);
		if (!is_turbo_clause(vp,cp,xp,&q[j])) {
		    r = 0;
		    STK_LEAVE(q);
		}
		j++;
	    }
	    xptr++;
	}
	q[0] = xp;
	// print_lit_array("TURBO clause", q, j);
    } STK_END(q);
    return r;
}

#define NEXT do { wlp = &wl->next; goto next; } while(0)
// #define NEXT goto next1

// xl was made false: every rule whose sum has it lost a's worth of
// slack already (pb_assign).  Below c the rule is a conflict,
// recorded as the clauses are; else every term whose coefficient the
// slack cannot spare is implied true, the rule its reason.  The terms
// are by coefficient descending, so the walk stops at the first that
// fits.
// The sweep of an equality's columns (the column propagator of
// doc/PB.md) over counts T (terms true) and U (terms undecided) per
// column: up with the interval the carry into each column may take,
// against the parity of the bit of c, and -- when down is asked --
// down with the interval the carry out of each may take, 0 at the
// top, which bounds the count of true terms in the column; a count
// pinned at T + U says the undecided terms are true, at T false, into
// pin[].  Returns 0 when the sum cannot be c, else 1.  The intervals
// are exact per column, the relaxation is that a term in several
// columns is counted independently in each.
static int pb_eq_sweep(pbrule_t* rp, const uint32_t* T, const uint32_t* U,
		       int down, ival_t* pin)
{
    uint32_t ncol = rp->ncol;
    int64_t cin_lo[PB_MAX_COL+1], cin_hi[PB_MAX_COL+1];
    int64_t ol, oh;
    uint32_t j;

    cin_lo[0] = cin_hi[0] = 0;
    for (j = 0; j < ncol; j++) {
	int64_t cj = (int64_t)((rp->c >> j) & 1);
	int64_t tlo = (int64_t)T[j] + cin_lo[j];
	int64_t thi = (int64_t)(T[j] + U[j]) + cin_hi[j];
	if (tlo < cj) tlo = cj;
	if ((tlo - cj) & 1) tlo++;
	if ((thi - cj) & 1) thi--;
	if (tlo > thi)
	    return 0;
	cin_lo[j+1] = (tlo - cj) >> 1;
	cin_hi[j+1] = (thi - cj) >> 1;
    }
    if (cin_lo[ncol] > 0)
	return 0;
    if (!down)
	return 1;
    ol = oh = 0;
    for (j = ncol; j-- > 0; ) {
	int64_t cj = (int64_t)((rp->c >> j) & 1);
	int64_t Tj = T[j], Uj = U[j];
	int64_t ilo = cin_lo[j], ihi = cin_hi[j];
	int64_t slo, shi, nlo, nhi;
	if (ol < cin_lo[j+1]) ol = cin_lo[j+1];
	if (oh > cin_hi[j+1]) oh = cin_hi[j+1];
	if (ol > oh)
	    return 0;
	slo = cj + 2*ol - ihi;              // the true terms: cj + 2*out - in
	shi = cj + 2*oh - ilo;
	if (slo < Tj) slo = Tj;
	if (shi > Tj + Uj) shi = Tj + Uj;
	if (ilo == ihi) {                   // the parity is set
	    int64_t par = (cj - ilo) & 1;
	    if ((slo & 1) != par) slo++;
	    if ((shi & 1) != par) shi--;
	}
	if (slo > shi)
	    return 0;
	pin[j] = (Uj == 0) ? I_UNDEF : (slo == Tj + Uj) ? I_TRUE
	    : (shi == Tj) ? I_FALSE : I_UNDEF;
	nlo = cj + 2*ol - shi;              // the carry in: cj + 2*out - count
	nhi = cj + 2*oh - slo;
	ol = (nlo > ilo) ? nlo : ilo;
	oh = (nhi < ihi) ? nhi : ihi;
    }
    return 1;
}

// What an equality says now.  With the guard false the sum must miss
// c, which forces only the last undecided term.  Else the sweep up:
// a sum that cannot be c is a conflict under a true guard, the guard
// forced false under an undecided one; a feasible sweep with every
// term decided makes an undecided guard true.  Under a true guard
// the sweep down forces what it pins.  Returns 0 for a conflict,
// else 1.  detect: say but do not force.
static int pb_eq_propagate(varp_t* vp, pbrule_t* rp, int level, int detect)
{
    ival_t gv = pb_guard(vp, rp);
    cix_t cix = MAKE_PB_CIX(rp->rix);
    uint32_t ncol = rp->ncol;
    uint32_t T[PB_MAX_COL], U[PB_MAX_COL];
    ival_t pin[PB_MAX_COL];
    uint32_t j;

    if (gv == I_FALSE) {
	if (rp->nundef == 0)
	    return (rp->sum == rp->c) ? 0 : 1;
	if ((rp->nundef == 1) && !detect) {
	    for (j = 0; j < rp->n; j++) {
		lit_t l = rp->t[j].l;
		if (get_value(vp, l) == I_UNDEF) {
		    if (rp->sum == rp->c)
			put_l(vp, l, I_TRUE, cix, level);
		    else if (rp->sum + rp->t[j].a == rp->c)
			put_l(vp, l, I_FALSE, cix, level);
		    break;
		}
	    }
	}
	return 1;
    }
    for (j = 0; j < ncol; j++) {
	T[j] = rp->col[j].ntrue;
	U[j] = rp->col[j].nundef;
    }
    if (!pb_eq_sweep(rp, T, U, (gv == I_TRUE) && !detect, pin)) {
	if (gv == I_TRUE)
	    return 0;
	if (!detect)
	    put_l(vp, rp->g, I_FALSE, cix, level);
	return 1;
    }
    if (gv == I_UNDEF) {
	if ((rp->nundef == 0) && !detect)   // decided and feasible: it is c
	    put_l(vp, rp->g, I_TRUE, cix, level);
	return 1;
    }
    if (detect)
	return 1;
    for (j = 0; j < ncol; j++) {
	if (pin[j] != I_UNDEF) {
	    uint32_t k, off = rp->col[j].off, cnt = rp->col[j].cnt;
	    for (k = off; k < off + cnt; k++) {
		lit_t l = rp->t[rp->cterm[k]].l;
		if (get_value(vp, l) == I_UNDEF)
		    put_l(vp, l, pin[j], cix, level);
	    }
	}
    }
    return 1;
}

// the rule is a conflict: record it as the clauses are; 0 to stop
// (the caller returns -1), 1 to go on collecting
static int pb_record_conflict(varp_t* vp, pbrule_t* rp)
{
    cix_t cix = MAKE_PB_CIX(rp->rix);
    if (vp->max_conflicting == 1) {
	vp->conflicting_clauses[vp->num_conflicting++] = cix;
	return 0;
    }
    else if (vp->num_conflicting < vp->max_conflicting) {
	vp->conflicting_clauses[vp->num_conflicting++] = cix;
	rp->conflict = 1;
	return 1;
    }
    return 0;
}

static int pb_propagate(varp_t* vp, lit_t xl, int level)
{
    literal_t* lp = l2ll(vp, xl);
    uint32_t i;
    int r = 0;

    for (i = 0; i < lp->npws; i++) {
	pbrule_t* rp = lp->pws[i].rp;
	uint64_t room;
	uint32_t j;

	if (rp->conflict)
	    continue;
	if (rp->eq) {
	    if (pb_eq_propagate(vp, rp, level, r < 0) == 0) {
		if (!pb_record_conflict(vp, rp))
		    return -1;
		r = -1;
	    }
	    continue;
	}
	if (rp->slack < rp->c) {
	    if (!pb_record_conflict(vp, rp))
		return -1;
	    r = -1;
	    continue;
	}
	if (r < 0)
	    continue;
	room = rp->slack - rp->c;
	for (j = 0; (j < rp->n) && (rp->t[j].a > room); j++) {
	    lit_t l = rp->t[j].l;
	    if (get_value(vp, l) == I_UNDEF) {
		put_nq_l(vp, l, I_TRUE, MAKE_PB_CIX(rp->rix), level);
		if (vp->opt.qtype != q_fifo)
		    qs_push(vp, neg_l(l));
	    }
	}
    }
    return r;
}

// Propagate the falsity of xl: walk the clauses watching xl.
// The vector is compacted in place while walking: entries that stay are
// copied down to j, entries whose watch moves are dropped.
static int bcp_clauses(varp_t* vp, lit_t xl, int level, int depth)
{
    literal_t* lp = l2ll(vp, xl);
    watch_t* ws = lp->ws;
    uint32_t n = lp->nws;
    uint32_t i = 0, j = 0;
    int r = 0;

    DBG_BCP("%sBcp_clauses: %s\r\n", indent(level),format_lit(vp, neg_l(xl)));

    // the rules whose sum has xl: a conflict among them ends the
    // propagation when one conflict is all that is collected, else
    // the clauses are walked too
    if (lp->npws && (pb_propagate(vp, xl, level) < 0)) {
	if ((vp->max_conflicting == 1) ||
	    (vp->num_conflicting >= vp->max_conflicting))
	    return -1;
	r = -1;
    }

    while (i < n) {
	watch_t w = ws[i++];
	clause_t* cp;
	lit_t* lit;
	int k;
	ival_t lw;
	uint32_t p;

	// satisfied by the blocker: the clause is not even loaded.  at
	// level 0 it is loaded so that it can be retired for good.
	if (level && (get_value(vp, w.blocker) == I_TRUE)) {
	    COUNT(vp, CLAUSE_DEAD_COUNTER);
	    ws[j++] = w;
	    continue;
	}
	cp = w.cp;
	if (cp->dead || cp->conflict) { ws[j++] = w; continue; }
#if defined(DEBUG_BCP)
	print_sym_clause(vp, "  bcp: ", cp);
#endif
	lit = cp->lit;
	if (cp->size == 0) { // monitor: lsize gives the actual size
	    COUNT(vp, CLAUSE_MON_COUNTER);
	    for (p = 1; p < cp->lsize; p++) {
		if (get_value(vp, lit[p]) == I_UNDEF) {
		    swap_lit(lit, 0, p);
		    watch_push(vp, lit[0], cp, LIT_FALSE);  // moved, drop here
		    goto next;
		}
	    }
	    DBG1("monitor clause %d trigger\r\n", cp->cix);
	    ws[j++] = w;   // all literals have values: trigger (todo)
	    continue;
	}
	k = (lit[0] == xl) ? 0 : 1;  // which of the two watches is ours
	if ((lw = get_value(vp, lit[1-k])) == I_TRUE) {
	    w.blocker = lit[1-k];
	    goto dead;
	}
	switch(cp->size) {
	case 2:
	    COUNT(vp, CLAUSE_2_COUNTER);
	    break;
	case 3:
	    COUNT(vp, CLAUSE_3_COUNTER);
	    switch(get_value(vp, lit[2])) {
	    case I_TRUE:
		w.blocker = lit[2];
		goto dead;
	    case I_FALSE:
		break;
	    default:
		swap_lit(lit, k, 2);
		goto moved;
	    }
	    break;
	default:
	    COUNT(vp, CLAUSE_N_COUNTER);
	    for (p = 2; p < cp->size; p++) {
		switch(get_value(vp, lit[p])) {
		case I_FALSE:
		    break;
		case I_TRUE:
		    w.blocker = lit[p];
		    goto dead;
		default:
		    swap_lit(lit, k, p);
		    goto moved;
		}
	    }
	    break;
	}
	if (lw == I_FALSE) { // conflict
	    ws[j++] = w;
	    if (vp->max_conflicting == 1) {
		vp->conflicting_clauses[vp->num_conflicting++] = cp->cix;
		r = -1;
		break;
	    }
	    else if (vp->num_conflicting < vp->max_conflicting) {
		vp->conflicting_clauses[vp->num_conflicting++] = cp->cix;
		cp->conflict = 1;
		continue;
	    }
	    else {
		r = -1;
		break;
	    }
	}
	// unit: lit[1-k] is implied
	put_nq_l(vp, lit[1-k], I_TRUE, cp->cix, level);
	if (level == 0) {
	    cp->dead = 1;
	    vp->cdead[GET_SI(cp->cix)]++;
	    schedule_unwatch_clause(vp, cp);
	}
	w.blocker = lit[1-k];
	ws[j++] = w;
	switch (vp->opt.qtype) {
	case q_fifo:      // bcp() reaches it on the trail
	    break;
	case q_lifo:
	    qs_push(vp, neg_l(lit[1-k]));
	    break;
	case q_recursive:
	    if (depth == 0) {
		qs_push(vp, neg_l(lit[1-k]));
	    }
	    else if (bcp_clauses(vp, neg_l(lit[1-k]), level, depth-1) < 0) {
		r = -1;   // recorded down there; keep the rest of this vector
		goto out;
	    }
	    break;
	}
	continue;

    moved:
	// the watch on xl moves to lit[k]: append there, drop here
	watch_push(vp, lit[k], cp, lit[1-k]);
	continue;

    dead:
	COUNT(vp, CLAUSE_DEAD_COUNTER);
	if (level == 0) {
	    cp->dead = 1;
	    vp->cdead[GET_SI(cp->cix)]++;
	    schedule_unwatch_clause(vp, cp);
	}
	ws[j++] = w;
	continue;

    next:
	continue;
    }
out:
    // keep whatever was not examined (after a conflict)
    while (i < n) ws[j++] = ws[i++];
    lp->nws = j;

    if ((level == 0) && vp->opt.xref)
	kill_clauses(vp, neg_l(xl));
    return r;
}

#ifdef PB_DEBUG
// every rule's slack as it should be, every trail literal's tpos as
// its slot; said when not
static void pb_debug_check(varp_t* vp, const char* where)
{
    size_t i;
    int lev;
    for (i = 0; i < dynvar_size(vp->rules); i++) {
	pbrule_t* rp = vp->rules[i];
	uint64_t s = 0;
	uint32_t j;
	if (rp == NULL) continue;
	for (j = 0; j < rp->n; j++)
	    if (get_value(vp, rp->t[j].l) != I_FALSE) s += rp->t[j].a;
	if (s != rp->slack)
	    enif_fprintf(stderr, "%s: rule %u slack %lu should be %lu (level %d)\r\n",
			 where, rp->rix, (unsigned long) rp->slack, (unsigned long) s, vp->level);
	if (rp->eq) {
	    uint64_t sum = 0;
	    uint32_t nu = 0, k;
	    for (j = 0; j < rp->n; j++) {
		ival_t v = get_value(vp, rp->t[j].l);
		if (v == I_TRUE) sum += rp->t[j].a;
		else if (v == I_UNDEF) nu++;
	    }
	    if ((sum != rp->sum) || (nu != rp->nundef))
		enif_fprintf(stderr, "%s: rule %u sum %lu/%u should be %lu/%u (level %d)\r\n",
			     where, rp->rix, (unsigned long) rp->sum, rp->nundef,
			     (unsigned long) sum, nu, vp->level);
	    for (k = 0; k < rp->ncol; k++) {
		uint32_t nt = 0, nd = 0, m;
		for (m = rp->col[k].off; m < rp->col[k].off + rp->col[k].cnt; m++) {
		    ival_t v = get_value(vp, rp->t[rp->cterm[m]].l);
		    if (v == I_TRUE) nt++; else if (v == I_UNDEF) nd++;
		}
		if ((nt != rp->col[k].ntrue) || (nd != rp->col[k].nundef))
		    enif_fprintf(stderr, "%s: rule %u column %u %u/%u should be %u/%u\r\n",
				 where, rp->rix, k, rp->col[k].ntrue, rp->col[k].nundef, nt, nd);
	    }
	}
    }
    for (lev = 0; lev <= vp->level; lev++) {
	lit_t* tv = bindings(vp, &vp->bnd[lev]);
	int k;
	for (k = 0; k < vp->bnd[lev].size; k++) {
	    varlev_t* vlp = &vp->var_lev[INDEX(tv[k])];
	    if ((vlp->level != lev) || (vlp->tpos != vp->bnd[lev].offs + k))
		enif_fprintf(stderr, "%s: trail %d@%d (slot %u) has level %d tpos %u\r\n",
			     where, export_l(tv[k]), lev, vp->bnd[lev].offs + k,
			     vlp->level, vlp->tpos);
	}
    }
}
#endif

static int bcp(varp_t* vp)
{
    lit_t xl;
    int r = 0;
    int level = vp->level;
    int level_size0 = vp->bnd[level].size; // size before bcp
    int level_size;
    
    COUNT(vp, BCP_COUNTER);
#ifdef PB_DEBUG
    pb_debug_check(vp, "bcp");
#endif
    if (vp->opt.qtype == q_fifo) {
	while (vp->qhead < trail_top(vp)) {
	    xl = neg_l(vp->bnd_map[vp->qhead++]);  // the literal made false
	    DBG_BCP("%sBcp: %s\r\n", indent(level), format_lit(vp, xl));
	    if ((r = bcp_clauses(vp, xl, level, MAX_BCP_DEPTH)) < 0) {
		COUNT(vp, CONFLICT_COUNTER);
		break;
	    }
	}
    }
    else {
	while (vp->qn > 0) {
	    xl = vp->qs[--vp->qn];
	    DBG_BCP("%sBcp: %s\r\n", indent(level), format_lit(vp, xl));
	    if ((r = bcp_clauses(vp, xl, level, MAX_BCP_DEPTH)) < 0) {
		COUNT(vp, CONFLICT_COUNTER);
		break;
	    }
	}
	vp->qhead = trail_top(vp);
    }
    level_size = vp->bnd[0].size; // size after bcp    
    set_max_bound(vp);
    if (level == 0) {
	if (get_num_subscribers(vp) > 0) { // report all permanent bindings
	    lit_t* bpv = bindings_at(vp, 0);
	    int i = vp->report_index;
	    while(i < level_size) {
		lit_t xl = bpv[i];
		DBG0("log index=%d %s\r\n", i, format_lit(vp,xl));
		log_permanent(vp, xl, LIT_NONE);
		i++;
	    }
	}
	vp->report_index = level_size; // always move report_index
    }
    vp->counter[PROPAGATION_COUNTER] += (vp->bnd[level].size - level_size0);
    return r;
}

// run unwatch, remove clauses that are dead (level=0)
static void bcp_unwatch(varp_t* vp)
{
    size_t n = dynvar_size(vp->unwatch);
    int i;

    for (i = 0; i < (int)n; i++) {
	clause_t* cp = vp->unwatch[i];
	clause_unwatch(vp, cp);
	cp->unwatch = 0;
    }
    dynvar_resize(vp->unwatch, 0);
    // dynvar_set_capacity(vp->unwatch, 1);
}

// bcp:
//  return false  when conflict is found
//         true   when no conflict is found
//         turbo  when turbo-first rule is used
//         {turbo,[literal()]} when turbo-all rule is used
//
static ERL_NIF_TERM varp_bcp(ErlNifEnv* env, int argc,
			     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    ERL_NIF_TERM turbo = enif_make_list(env, 0);

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (argc >= 2) {
	if (!enif_is_list(env, argv[1]))
	    return enif_make_badarg(env);
	turbo = argv[1];
    }
    vp->caller_env = env;
    vp->num_conflicting = 0;
    bcp(vp);
    vp->caller_env = NULL;
    if (dynvar_size(vp->unwatch)) bcp_unwatch(vp);
    if (vp->num_conflicting) {
	lqueue_clear(vp);
	DBG("num conflicts = %d\r\n", vp->num_conflicting);
	// clear all conflict flags
	clear_conflict_marks(vp,vp->conflicting_clauses, vp->num_conflicting);
	return enif_make_boolean(env, false);
    }
    if (!enif_is_empty_list(env, turbo)) {
	ERL_NIF_TERM head, tail;
	ERL_NIF_TERM turbo_list = enif_make_list(env, 0);
	size_t nturbo = 0;
	int turbo_all = false;  // check all or first? first is default
	if (argc >= 3) {
	    if (!enif_get_boolean(env, argv[2], &turbo_all))
		return enif_make_badarg(env);
	}

	// FIXME: use vif_get_lit_list ...
	while (enif_get_list_cell(env, turbo, &head, &tail)) {
	    lit_t xp;
	    if (!vif_get_lit(env, vp, head, &xp))
		return enif_raise_exception(env, ATOM(literal));
	    if (bcp_turbo(vp, xp)) {
		if (!turbo_all)
		    return ATOM(turbo);
		turbo_list = enif_make_list_cell(env, head, turbo_list);
		nturbo++;
	    }
	    turbo = tail;
	}
	if (!enif_is_empty_list(env, turbo))
	    return enif_make_badarg(env);
	if (nturbo)
	    return enif_make_tuple2(env, ATOM(turbo), turbo_list);
    }
    return enif_make_boolean(env, true);
}

// undo

// undo(Vp) / undo(Vp, Base): flip the latest decision that still has
// its other value to try, undoing the levels above it. Base is the
// level the search must stay above: the assumptions of a cube sit on
// the levels 1..Base and are never flipped. false when nothing is left.
static ERL_NIF_TERM varp_undo(ErlNifEnv* env, int argc,
			      const ERL_NIF_TERM argv[])
{
    varp_t* vp;
    int level;
    int base = 0;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (argc == 2) {
	if (!enif_get_int(env, argv[1], &base) || (base < 0))
	    return enif_make_badarg(env);
    }

    while((level = vp->level) > base) {
	unbind_level(vp, level);
	if (vp->bnd[level].decision != LIT_FALSE) {
	    lit_t xl = vp->bnd[level].decision;
#if defined(DEBUG_ORDER)
	    enif_fprintf(stdout, "undo_bound=%s@%d\r\n",
			 format_lit(vp, xl), level);
#endif
	    order_set_top(vp, var_l(vp, xl));
	}
	switch(vp->bnd[level].t) {
	case uSET:
	    vp->bnd[level].decision = neg_l(vp->bnd[level].decision);
	    vp->bnd[level].t = uTOGGLE;
	    return enif_make_boolean(env, true);
	case uTOGGLE:
	    DBG("fixme: undo uTOGGLE\r\n");
	    return enif_make_boolean(env, false);
	case uDONE:
	    init_level(vp, level);
	    break;
	case uUNDEF:
	default:
	    DBG("fixme: undo uUNDEF\r\n");
	    return enif_make_boolean(env, false);
	}
	if (level == base+1)
	    break;
	pop_level(vp);
    }
    return enif_make_boolean(env, false);
}

// nbcp:
//  return false  when conflict is found
//         true   when model is found
//

static ERL_NIF_TERM varp_nbcp(ErlNifEnv* env, int argc,
			      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int x1;
    int32_t level;
    lit_t xp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);

    level = vp->level;
    vp->num_conflicting = 0;
    vp->caller_env = env;

    DBG("nbcp: level=%d, t=%s, decision=%s\r\n",
	level, bnd_state_name[vp->bnd[level].t],
	format_lit(vp, vp->bnd[level].decision));

    switch(vp->bnd[level].t) {
    case uUNDEF:
	vp->bnd[level].decision = LIT_FALSE;
	if ((x1 = decide_var(vp)) == 0) {
	    vp->caller_env = NULL;
	    return enif_make_boolean(env, true);  // model
	}
	DBG_ORDER("%sNbcp: t=uUNDEF x1=%d\r\n", indent(level), x1);
	break;
    case uSET:
	DBG_ORDER("%sNbcp: t=uSET\r\n", indent(level));
	goto bcp;
    case uTOGGLE:
	// NOTE! xp is already toggled by undo!
	xp = vp->bnd[level].decision;
	put_l(vp, xp, vp->bnd[level].value, CLAUSE_NONE, level);
	vp->bnd[level].t = uDONE;
	DBG_ORDER("%sNbcp: t=uTOGGLE decision=%s\r\n",
		  indent(level), format_lit(vp, xp));
	goto bcp;
    case uDONE:
	DBG("try to bcp t=uDONE state\r\n");
	vp->caller_env = NULL;
	return enif_make_badarg(env);
    default:
	DBG("unknown bcp state\r\n");
	vp->caller_env = NULL;
	return enif_make_badarg(env);
    }
    if (level == 0)
	goto bcp;
next:
    xp = vindex_l(vp, x1);
    COUNT(vp, DECISION_COUNTER);
    vp->bnd[level].decision = xp;
    vp->bnd[level].t = uSET;
    vp->bnd[level].value = decide_phase(vp, xp);    
    put_l(vp, xp, vp->bnd[level].value, CLAUSE_NONE, level);
    DBG_ORDER("%sNbcp: next decision=%d\r\n",
	      indent(level), x1);
bcp:
    bcp(vp);
    if (dynvar_size(vp->unwatch)) bcp_unwatch(vp);
    if (vp->num_conflicting == 0) {
	x1 = decide_var(vp);
	DBG_ORDER("%sNbcp: step x1=%d\r\n", indent(level), x1);
	if (x1 == 0) {
	    vp->caller_env = NULL;
	    return enif_make_boolean(env, true);  // model
	}
	push_level(vp);
	level++;
	goto next;
    }
    DBG_NBCP("%sContradiction\r\n", indent(level));
    // conflict found
    vp->caller_env = NULL;
    lqueue_clear(vp);
    DBG("num conflicts = %d\n", vp->num_conflicting);
    clear_conflict_marks(vp,vp->conflicting_clauses, vp->num_conflicting);
    return enif_make_boolean(env, false);
}

// check all literals in lit that they are constistent
// either undefined or have the same sign as the bound variable
// return -1 if consistent, otherwise index to first inconsistent literal
static int vconsistent(varp_t* vp, int pos, lit_t* lp, int len)
{
    while(len--) {
	lit_t xi = *lp++;
	ival_t v = get_value(vp, L_VAR(xi));  // variable value
	if (v != I_UNDEF) {
	    if (I_SIGN(v) != L_SIGN(xi))
		return pos;
	}
	pos++;
    }
    return -1;
}

static int bcp1(ErlNifEnv* env, varp_t* vp)
{
    vp->caller_env = env;
    vp->num_conflicting = 0;
    bcp(vp);
    vp->caller_env = NULL;
    if (vp->num_conflicting) {
	lqueue_clear(vp);
	clear_conflict_marks(vp,vp->conflicting_clauses,vp->num_conflicting);
	return 0;
    }
    return 1;
}

//
// varp:vbcp(Vp::varp(), [literal()]) ->
//                         {integer(),literal()} | true | false.
// varp:vbcp(Vp::varp(), [literal()], SingleLevel) ->
//                         {integer(),literal()} | true | false.

static ERL_NIF_TERM varp_vbcp(ErlNifEnv* env, int argc,
			      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int single_level = false;
    int len;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);    
    if (!vif_load_tlit(env, vp, &len, argv[1]))
    	return enif_make_badarg(env);
    if (argc >= 3) {
	if (!enif_get_boolean(env, argv[2], &single_level))
	    return enif_make_badarg(env);
    }
    if (single_level) {
	int i;
	for (i = 0; i < len; i++) {
	    if (!bind_lit(vp, vp->tlit[i], I_TRUE))
		return enif_make_tuple2(env,
					enif_make_int(env,TUPLEINDEX(i)),
					make_lit(env, vp->tlit[i]));
	}
	push_level(vp);
	if (!bcp1(env, vp))
	    return enif_make_boolean(env, false);
	return enif_make_boolean(env, true);
    }
    else {
	int i, j;
	PRINT_LIT_ARRAY("vconsistent?",vp->tlit,len);
	if ((j = vconsistent(vp, 0, vp->tlit, len)) >= 0)
	    return enif_make_tuple2(env,
				    enif_make_int(env,TUPLEINDEX(j)),
				    make_lit(env, vp->tlit[j]));
	for (i = 0; i < len; i++) {
	    if (i > 0) push_level(vp);
	    if (!decide_lit(vp, vp->tlit[i], I_TRUE)) {
		DBG("decide_lit is not consistent!\r\n");
	    }
	    if (!bcp1(env, vp))
		return enif_make_boolean(env, false);
	    PRINT_LIT_ARRAY("vconsistent?",vp->tlit+i,len-i);
	    if ((j = vconsistent(vp, i, &vp->tlit[i], len-i)) >= 0) {
		return enif_make_tuple2(env,
					enif_make_int(env,TUPLEINDEX(j)),
					make_lit(env, vp->tlit[j]));
	    }
	}
	return enif_make_boolean(env, true);
    }
}


// Count total size of memory used by literals used by clauseset
// FIXME: count all memory used by segments
static size_t clauseset_memory_size(varp_t* vp, int si)
{
    size_t size = dynvec_size(vp->clauseset,si)*sizeof(clause_t);
    int n = (int)dynvec_size(vp->clauseset, si);
    int i;
    for (i = 0; i < n; i++) {
	clause_t* cp = get_clause(vp, MAKE_CIX(si,i));
	size += cp->size*sizeof(lit_t);
    }
    return size;
}

static size_t xref_memory_size(varp_t* vp)
{
    size_t size = 0;
    if (vp->opt.xref) {
	int vn = (int)dynvar_size(vp->var_map);
	int i;
	for (i = 1; i < vn; i++) {
	    size += dynarray_size(vp->var_map[i]->lit[0].xref)*sizeof(cix_t);
	    size += dynarray_size(vp->var_map[i]->lit[1].xref)*sizeof(cix_t);
	}
    }
    return size;
}

static size_t sref_memory_size(varp_t* vp)
{
    size_t size = 0;
    int vn = dynvar_size(vp->var_map);
    int i;
    for (i = 1; i < vn; i++) {
	size += dynarray_size(vp->var_map[i]->lit[0].sref)*sizeof(sref_t);
	size += dynarray_size(vp->var_map[i]->lit[1].sref)*sizeof(sref_t);
    }
    return size;
}

static ERL_NIF_TERM make_ignore(ErlNifEnv* env, ignore_t value)
{
    switch(value) {
    case false: return ATOM(false);
    case true:  return ATOM(true);
    case ign:   return ATOM(ignore);
    default:    return ATOM(undefined);
    }
}

// get stat information
static ERL_NIF_TERM varp_getstat(ErlNifEnv* env, int argc,
				 const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    nif_ctx_t* ctx = (nif_ctx_t*) enif_priv_data(env);    
    varp_t* vp;
    int stat;
    ERL_NIF_TERM key;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);

    if (!get_key(env, argv[1], &key))
	return enif_raise_exception(env, ATOM(arg1));    

    if ((stat = lookup_atom(ctx->stat_hash, STAT_HASH_SIZE, key)) < 0) {
	return enif_raise_exception(env, ATOM(arg1));
    }
    switch(stat) {
    case STAT_LEVEL:
	return enif_make_uint(env, vp->level);
    case STAT_SIZE:
	return enif_make_uint(env, vp->opt.vsize);
    case STAT_BCP_COUNTER:
    case STAT_NUMBER_OF_BCPS:	 // ALIAS
	return enif_make_uint64(env, vp->counter[BCP_COUNTER]);
    case STAT_CONFLICT_COUNTER:
    case STAT_NUMBER_OF_CONFLICTS: // ALIAS
	return enif_make_uint64(env, vp->counter[CONFLICT_COUNTER]);
    case STAT_NUMBER_OF_PROPAGATIONS:
	return enif_make_uint64(env, vp->counter[PROPAGATION_COUNTER]);
    case STAT_NUMBER_OF_DECISIONS:
	return enif_make_uint64(env, vp->counter[DECISION_COUNTER]);
    case STAT_CLAUSE_N_COUNTER:
	return enif_make_uint64(env, vp->counter[CLAUSE_N_COUNTER]);
    case STAT_CLAUSE_M_COUNTER:	
	return enif_make_uint64(env, vp->counter[CLAUSE_MON_COUNTER]);
    case STAT_CLAUSE_2_COUNTER:
	return enif_make_uint64(env, vp->counter[CLAUSE_2_COUNTER]);
    case STAT_CLAUSE_3_COUNTER:
	return enif_make_uint64(env, vp->counter[CLAUSE_3_COUNTER]);
    case STAT_CLAUSE_D_COUNTER:
	return enif_make_uint64(env, vp->counter[CLAUSE_DEAD_COUNTER]);
    case STAT_MARK_COUNTER:
	return enif_make_uint64(env, vp->counter[MARK_COUNTER]);
    case STAT_DECISION_COUNTER:
	return enif_make_uint64(env, vp->counter[DECISION_COUNTER]);
    case STAT_NUMBER_OF_CONFLICTING_CLAUSES:
	return enif_make_int(env, vp->num_conflicting);
    case STAT_NUMBER_OF_VARIABLES:
	return enif_make_int(env, dynvar_size(vp->var_map)-1);
    case STAT_NUMBER_OF_CLAUSES:
	return enif_make_int(env, get_number_of_clauses(vp));
    case STAT_NUMBER_OF_DEAD_CLAUSES: {
	int n = vp->cdead[DELTA]+vp->cdead[GAMMA]+
	    vp->cdead[BETA]+vp->cdead[ALPHA];
	return enif_make_int(env, n);
    }
    case STAT_NUMBER_OF_LEARNT_CLAUSES:
	return enif_make_int(env, vp->cnum[GAMMA]);
    case STAT_LEARNT_COUNTER:
	return enif_make_uint64(env, vp->counter[LEARNT_COUNTER]);
    case STAT_LEARNT_LITERAL_COUNTER:
	return enif_make_uint64(env, vp->counter[LEARNT_LITERAL_COUNTER]);
    case STAT_NUMBER_OF_FIXED_VARIABLES:  // bound at level 0, for good
	return enif_make_int(env, vp->bnd[0].size);
    case STAT_NUMBER_OF_BOUND_VARIABLES:
	return enif_make_int(env, get_num_bound(vp));
    case STAT_NUMBER_OF_SUBST_VARIABLES:
	return enif_make_int(env, vp->num_subst);
    case STAT_NUMBER_OF_UNBOUND_VARIABLES: {
	int n = (dynvar_size(vp->var_map)-1) - get_num_bound(vp);
	return enif_make_int(env, n);
    }
    case STAT_MAX_LEVEL: {
	int val = get_and_reset_max_level(vp);
	return enif_make_int(env, val);
    }
    case STAT_MIN_LEVEL: {
	int val = get_and_reset_min_level(vp);
	return enif_make_int(env, val);
    }
    case STAT_MAX_BOUND: {
	size_t val = get_and_reset_max_bound(vp);
	return enif_make_ulong(env, (unsigned long)val);
    }

    case STAT_MEMORY_LITERAL_SIZE:
	return enif_make_uint(env, sizeof(literal_t));

    case STAT_MEMORY_VARIABLE_SIZE:
	return enif_make_uint(env, sizeof(variable_t));

    case STAT_MEMORY_CLAUSE_SIZE:
	return enif_make_uint(env, sizeof(clause_t));
    case STAT_MEMORY_SYMBOL_SIZE:
	return enif_make_uint(env, sizeof(symbol_t));
    case STAT_MEMORY_SIZE: {
	// memory size of variables / clauses - fixme add everything!
	int i;
	unsigned int size =
	    sizeof(varp_t) + 
	    dynvar_size(vp->var_map)*sizeof(variable_t) +
	    clauseset_memory_size(vp, DELTA) +
	    clauseset_memory_size(vp, GAMMA) +
	    clauseset_memory_size(vp, ALPHA) +
	    clauseset_memory_size(vp, BETA) +
	    xref_memory_size(vp) +
	    sref_memory_size(vp)
	    ;
	for (i = 0; i < MAX_NUM_SYMSTACKS; i++) {
	    size += dynvar_size(vp->symstack[i].symtab)*sizeof(dlist_t);
	    size += sizeof(symbol_t)*vp->symstack[i].snum;
	}
	size += dynvar_size(vp->lit_mark)*sizeof(markbits_t);
	size += dynvar_size(vp->lit_value);
	size += dynvar_size(vp->var_lev)*sizeof(varlev_t);
	return enif_make_uint(env, size);	
    }
    case STAT_VERSION:
	return enif_make_string(env, VARP_VSN, ERL_NIF_LATIN1);
    case STAT_LITERAL_SIZE:
	return enif_make_uint(env, 8*sizeof(lit_t));
    case STAT_LITERAL_INTEGER:
	return enif_make_boolean(env, true);
    case STAT_VALUE_PACKING:
	return enif_make_boolean(env, true);
    default:
	return enif_raise_exception(env, ATOM(arg1));
    }
}


static int addopt(varp_t* vp)
{
    size_t i = dynvar_size(vp->xopt);
    if (dynvar_resize(vp->xopt, i+1) < 0)
	return -1;
    memset(&vp->xopt[i], 0, sizeof(varp_option_t));
    return (int) i;
}

static int findopt(varp_t* vp, ERL_NIF_TERM key)
{
    int i;
    for (i = 0; i < (int)dynvar_size(vp->xopt); i++) {
	if (vp->xopt[i].key == key)
	    return i;
    }
    return -1;
}

// get option value
static ERL_NIF_TERM varp_getopt(ErlNifEnv* env, int argc,
				const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    nif_ctx_t* ctx = (nif_ctx_t*) enif_priv_data(env);
    varp_t* vp;
    int is_system = 2;
    int opt;
    ERL_NIF_TERM key;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);

    if (!get_key(env, argv[1], &key))
	return enif_raise_exception(env, ATOM(arg1));

    if (argc >= 3) {
	if (EQUAL_KEY(env, user, argv[2]))
	    is_system = 0;
	else if (EQUAL_KEY(env, system, argv[2]))
	    is_system = 1;
	else
	    return enif_raise_exception(env, ATOM(arg2));
    }

    if ((opt = lookup_atom(ctx->opt_hash, OPT_HASH_SIZE, key)) < 0) {
	// check "user/plugin" defined options
	int i;
	ERL_NIF_TERM term;
	if ((i = findopt(vp, key)) < 0) {
	    if (is_system == 1)
		return enif_raise_exception(env, ATOM(arg1));
	    return ATOM(undefined);
	}
	// ERL_NIF_BIN2TERM_SAFE ?
	enif_binary_to_term(env, vp->xopt[i].data, vp->xopt[i].size, &term, 0);
	return term;
    }
    switch(opt) {
    case OPT_QTYPE:
	switch(vp->opt.qtype) {
	case q_lifo: return ATOM(lifo);
	case q_fifo: return ATOM(fifo);
	case q_recursive: return ATOM(recursive);
	default: return ATOM(undefined);
	}
    case OPT_XREF:
	return enif_make_boolean(env, vp->opt.xref);
    case OPT_VSIDS:
	return enif_make_boolean(env, vp->opt.vsids);
    case OPT_HASH:
	return enif_make_boolean(env, vp->opt.hash);
    case OPT_INIT_PHASE:
	switch(vp->opt.init_phase) {
	case I_TRUE: return enif_make_boolean(env, 1);
	case I_FALSE: return enif_make_boolean(env, 0);
	case I_UNDEF: return enif_make_undefined(env);
	default: return enif_make_badarg(env); // internal?
	}
    case OPT_USE_PHASE:
	return enif_make_boolean(env, vp->opt.use_phase);
    case OPT_ALL_USED:
	return enif_make_boolean(env, vp->opt.all_used);
    case OPT_MAX_CONFLICTING:
	return enif_make_int(env, vp->max_conflicting);
    case OPT_SEED:
	return enif_make_uint64(env, vp->opt.seed);
    case OPT_DECAY:
	return enif_make_double(env, vp->opt.decay);
    case OPT_CARRY:
	return make_ignore(env, vp->opt.carry);
    case OPT_BORROW:
	return make_ignore(env, vp->opt.borrow);
    case OPT_OVERFLOW:
	return make_ignore(env, vp->opt.overflow);
    case OPT_DIVZ:
	return make_ignore(env, vp->opt.divz);
    case OPT_ICASE:
	return enif_make_boolean(env, vp->opt.icase);
    default:
	return enif_raise_exception(env, ATOM(arg1));
    }
}

// set config
static ERL_NIF_TERM varp_setopt(ErlNifEnv* env, int argc,
				const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    nif_ctx_t* ctx = (nif_ctx_t*) enif_priv_data(env);    
    varp_t* vp;
    ERL_NIF_TERM key;
    ERL_NIF_TERM value;
    int is_system = 2;  // not set
    int opt;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**)&vp))
	return enif_make_badarg(env);

    if (!get_key(env, argv[1], &key))
	goto bad_key;	
    value = argv[2];

    if (argc >= 4) {
	if (EQUAL_KEY(env, user, argv[3]))
	    is_system = 0;
	else if (EQUAL_KEY(env, system, argv[3]))
	    is_system = 1;
	else
	    return enif_raise_exception(env, ATOM(arg3));
    }
    if ((opt = lookup_atom(ctx->opt_hash, OPT_HASH_SIZE, key)) < 0) {
	ErlNifBinary bin;
	int i;
	if ((i = findopt(vp, key)) < 0) {
	    if (is_system == 1) {
		// we can not add new user options when system=1
		return enif_raise_exception(env, ATOM(arg1));
	    }
	    if ((i = addopt(vp)) < 0) {
		enif_release_binary(&bin);
		return enif_raise_exception(env, ATOM(memory_limit));
	    }
	    vp->xopt[i].key = key;
	}
	if (!enif_term_to_binary(env, value, &bin))
	    return enif_raise_exception(env, ATOM(arg2));
	// create or update
	vp->xopt[i].data = VARP_REALLOC(vp->xopt[i].data, bin.size);
	memcpy(vp->xopt[i].data, bin.data, bin.size);
	vp->xopt[i].size = bin.size;
	enif_release_binary(&bin);
	return enif_make_ok(env);
    }
    switch(opt) {
    case OPT_MAX_CONFLICTING: {
	int ivalue;
	if (!enif_get_int(env, value, &ivalue) || (ivalue < 0))
	    goto bad_value;
	if ((ivalue == 0) || (ivalue > MAX_CONFLICTING))
	    vp->max_conflicting = MAX_CONFLICTING;
	else
	    vp->max_conflicting = ivalue;
	return enif_make_ok(env);
    }
    case OPT_XREF: {
	int enable;
	if (!enif_get_boolean(env, value, &enable))
	    goto bad_value;
	if (enable && !vp->opt.xref) { // xref all clauses
	    int i, si;
	    vp->opt.xref = true;
	    for (si = 0; si < NUM_CSET; si++) {
		size_t n = dynvec_size(vp->clauseset, si);
		for (i = 0; i < (int)n; i++) {
		    if (xref_add_clause(vp, vp->clauseset[si][i]) < 0) {
			return enif_raise_exception(env, ATOM(memory_limit));
		    }
		}
	    }
	}
	else if (!enable && vp->opt.xref) { // teardown xref
	    int i, si;
	    for (si = 0; si < NUM_CSET; si++) {
		size_t n = dynvec_size(vp->clauseset, si);
		for (i = 0; i < (int)n; i++)
		    xref_del_clause(vp, vp->clauseset[si][i]);
	    }
	    vp->opt.xref = false;
	}
	return enif_make_ok(env);
    }
    case OPT_VSIDS: {
	int enable;
	if (!enif_get_boolean(env, value, &enable))
	    goto bad_value;
	if (enable && !vp->opt.vsids) {
	    cdlist_renumber(&vp->order_list);
	    vp->heap_dirty = 1;
	    vp->opt.vsids = true;
	}
	else if (!enable && vp->opt.vsids) {
	    vp->opt.xref = false;
	}
	return enif_make_ok(env);
    }
    case OPT_HASH: {
	int enable;
	if (!enif_get_boolean(env, value, &enable))
	    goto bad_value;
	if (enable && !vp->opt.hash) {      // hash all clauses
	    size_t n = vp->cnum[DELTA]+vp->cnum[GAMMA]+vp->cnum[BETA];
	    size_t size = next_pow2(n);

	    dynvar_resize(vp->hashtab, size);

	    clauseset_hash_insert(vp, BETA);
	    clauseset_hash_insert(vp, GAMMA);
	    clauseset_hash_insert(vp, DELTA);

	    vp->opt.hash = true;
	}
	else if (!enable && vp->opt.hash) { // remove hash
	    dynvar_clear(vp->hashtab);
	    allocator_cleanup(&vp->hlink_allocator);
	    vp->hnum = 0;
	    vp->opt.hash = false;
	}
	return enif_make_ok(env);
    }
    case OPT_QTYPE: {
	if (EQUAL_KEY(env, fifo, value))
	    vp->opt.qtype = q_fifo;
	else if (EQUAL_KEY(env, lifo, value))
	    vp->opt.qtype = q_lifo;
	else if (EQUAL_KEY(env, recursive, value))
	    vp->opt.qtype = q_recursive;
	else
	    goto bad_value;
	return enif_make_ok(env);
    }
    case OPT_USE_PHASE: {
	if (!vif_bool_config(env, value, &vp->opt.use_phase))
	    goto bad_value;
	return enif_make_ok(env);
    }
    case OPT_ALL_USED: {
	if (!vif_bool_config(env, value, &vp->opt.all_used))
	    goto bad_value;
	return enif_make_ok(env);
    }
    case OPT_INIT_PHASE: {
	if (!vif_ival_config(env, value, &vp->opt.init_phase))
	    goto bad_value;
	return enif_make_ok(env);
    }
    case OPT_SEED: {
	uint64_t seed;
	if (!enif_get_uint64(env, value, &seed))
	    goto bad_value;
	varp_set_seed(vp, seed);
	return enif_make_ok(env);
    }
    case OPT_DECAY: {
	double d;
	if (!enif_get_double(env, value, &d))
	    goto bad_value;
	vp->opt.decay = d;
	vp->heap_dirty = 1;
	return enif_make_ok(env);
    }
    // defined user options
    case OPT_CARRY: {
	if (!vif_ignore_config(env, value, &vp->opt.carry))
	    goto bad_value;
	return enif_make_ok(env);	
    }
    case OPT_BORROW: {
	if (!vif_ignore_config(env, value, &vp->opt.borrow))
	    goto bad_value;
	return enif_make_ok(env);	
    }
    case OPT_OVERFLOW: {
	if (!vif_ignore_config(env, value, &vp->opt.overflow))
	    goto bad_value;
	return enif_make_ok(env);
    }
    case OPT_DIVZ: {
	if (!vif_ignore_config(env, value, &vp->opt.divz))
	    goto bad_value;
	return enif_make_ok(env);
    }
    case OPT_ICASE: {
	if (!vif_bool_config(env, value, &vp->opt.icase))
	    goto bad_value;
	return enif_make_ok(env);
    }
    default:
	return enif_raise_exception(env, ATOM(arg1));
    }
bad_key:
    return enif_raise_exception(env, ATOM(arg1));

bad_value:
    return enif_raise_exception(env, ATOM(arg2));    
}

//
// add clause (and normalize, remove literals)
//
#if 0
static int cmp_abs_lit QSORT_ARGS(const void* ap,const void* bp,void* arg)
{
    (void) arg;
    lit_t a = *((lit_t*) ap);
    lit_t b = *((lit_t*) bp);
    if (a == b) return 0;
    if (INDEX(a) == INDEX(b)) {
	if (L_SIGN(a)) return -1;
	return 1;
    }
    else if (INDEX(a) == 0)  // TRUE > *
	return 1;
    else if (INDEX(b) == 0)
	return -1;
    else
	return INDEX(a) - INDEX(b);
}
#endif

// replace literals with constants when possible
static void eval_clause_array(varp_t* vp, lit_t* lit, size_t size)
{
    int i;
    for (i = 0; i < (int)size; i++) {
	if ((lit[i] == LIT_TRUE) || (lit[i] == LIT_FALSE))
	    ;
	else {
	    if (vp->var_lev[INDEX(lit[i])].level == 0) {
		switch(get_value(vp,lit[i])) {
		case I_TRUE:  lit[i] = LIT_TRUE; break;
		case I_FALSE: lit[i] = LIT_FALSE; break;
		case I_BOUND:
		case I_UNDEF:
		default: break;
		}
	    }
	}
    }
}

// normalize clause array 
static size_t norm_clause_array(varp_t* vp, lit_t* lit, size_t size, bool_t raw)
{
    int i, j;
    unsigned Tc=0, Fc=0;

    PRINT_LIT_ARRAY("   src", lit, size);

    // eval first since we must unmark "real" literals in the end!
    if (!raw)
	eval_clause_array(vp, lit, size);

    // PRINT_LIT_ARRAY("   eval", lit, size);
    
    for (i = 0; i < (int)size; i++) {
	if (is_marked(vp, lit[i], LIT_MARK0)) // A,..,A
	    lit[i] = LIT_FALSE;
	else if (is_marked(vp, neg_l(lit[i]), LIT_MARK0)) // !A,..,A
	    lit[i] = LIT_TRUE;
	else
	    set_marks(vp, lit[i], LIT_MARK0);
    }
    // remove constants and count constants found and unmark
    j = 0;
    for (i = 0; i < (int)size; i++) {
	clr_marks(vp, lit[i], LIT_MARK0);
	if (lit[i] == LIT_TRUE) Tc++;
	else if (lit[i] == LIT_FALSE) Fc++;
	else {
	    if (j < i)
		lit[j++] = lit[i];
	    else
		j++;
	}
    }
    // PRINT_LIT_ARRAY("del-dup", lit, size);
    if (j == 0) {
	if ((Tc==0) && (Fc>0))
	    lit[j++] = LIT_FALSE;
    }
    if (Tc>0) // add the T constant to the gate
	lit[j++] = LIT_TRUE;
    PRINT_LIT_ARRAY("   dest", lit, size);
#if defined(DEBUG_BCP)
    enif_fprintf(stdout, "%sclause: ", indent(vp->level));
    print_sym_array_nl(vp, lit, j);
#endif
    return j;	
}

size_t delta_8_count = 0;
size_t delta_16_count = 0;
size_t delta_32_count = 0;

// offset + lit8[i]  (offset = index<<1)
// lit8 = index7bit + sign
// lit16 = index15bit + sign
//#define LIT8(cp,i) ((cp)->offset + (cp)->lit8[i])
//#define LIT16(cp,i) ((cp)->offset + (cp)->lit16[i])
//#define LIT32(cp,i) (cp)->lit32[i]

static cix_t add_clause_array(varp_t* vp, int si, lit_t* lit,
			      size_t size, bool_t put_unit)
{
    clause_t* cp;
    uint32_t hvalue;
    cix_t cix;

    if ((size = norm_clause_array(vp, lit, size, false)) == 0)
	return CLAUSE_FALSE;

    if (lit[size-1] == LIT_TRUE)
	return CLAUSE_TRUE;

    if (size == 1) {  // unit
	if (lit[0] == LIT_FALSE)
	    return CLAUSE_FALSE;
	if (put_unit) { // else make a real clause of the unit
	    put_l(vp, lit[0], I_TRUE, CLAUSE_NONE, 0);
	    return CLAUSE_TRUE;
	}
    }
    if ((cp = clause_alloc(vp, si, size)) == NULL)
	return CLAUSE_NONE;
    hvalue = literal_array_hash(vp, lit, size);
#if 0
// TEST lit encode
    {
	int abs_max;
	int delta_max;
	int i;
	abs_max = INDEX(lit[0]);
	for (i = 1; i < (int)size; i++) {
	    int ind = INDEX(lit[i]);
	    if (ind > abs_max) abs_max = ind;
	}
	delta_max = 0;
	for (i = 1; i < (int)size; i++) {
	    int delta = abs_max - INDEX(lit[i]);
	    if (delta > delta_max) delta_max = delta;
	}
	if (delta_max < 0x7f) delta_8_count++;
	else if (delta_max < 0x7fff) delta_16_count++;
	else delta_32_count++;
    }
#endif    
    memcpy(cp->lit, lit, sizeof(lit_t)*size);
    cix = clause_insert(vp, si, cp, hvalue);
#if 0    
    if (GET_IX(cix) && (GET_IX(cix) % 100 == 0)) {
	printf("delta 8=%lu, 16=%lu, 32=%lu\r\n",
	       delta_8_count, delta_16_count, delta_32_count);
    }
#endif
    return cix;
}

//
// Pseudo-Boolean rules (pbrule_t): sum a_i*l_i >= c.
//

// The rule's counters from the values as they are
static void pb_slack(varp_t* vp, pbrule_t* rp)
{
    uint32_t i;
    uint64_t s = 0, sum = 0;
    uint32_t nu = 0;
    for (i = 0; i < rp->n; i++) {
	ival_t v = get_value(vp, rp->t[i].l);
	if (v != I_FALSE) s += rp->t[i].a;
	if (v == I_TRUE) sum += rp->t[i].a;
	if (v == I_UNDEF) nu++;
    }
    rp->slack = s;
    if (rp->eq) {
	uint32_t j;
	rp->sum = sum;
	rp->nundef = nu;
	for (j = 0; j < rp->ncol; j++) {
	    uint32_t k, nt = 0, nd = 0;
	    for (k = rp->col[j].off; k < rp->col[j].off + rp->col[j].cnt; k++) {
		ival_t v = get_value(vp, rp->t[rp->cterm[k]].l);
		if (v == I_TRUE) nt++;
		else if (v == I_UNDEF) nd++;
	    }
	    rp->col[j].ntrue = nt;
	    rp->col[j].nundef = nd;
	}
    }
}

// The columns of an equality: ncol from the most the sum can be, and
// the terms grouped by the bits of their coefficients.  -1 out of memory.
static int pb_columns(pbrule_t* rp)
{
    uint64_t sum = 0;
    uint32_t i, j, k, total = 0;
    for (i = 0; i < rp->n; i++) {
	sum += rp->t[i].a;
	total += __builtin_popcountll(rp->t[i].a);
    }
    rp->ncol = (sum == 0) ? 1 : 64 - __builtin_clzll(sum);
    if ((rp->col = VARP_ALLOC(rp->ncol*sizeof(pbcol_t))) == NULL)
	return -1;
    if ((rp->cterm = VARP_ALLOC((total ? total : 1)*sizeof(uint32_t))) == NULL)
	return -1;
    memset(rp->col, 0, rp->ncol*sizeof(pbcol_t));
    for (i = 0; i < rp->n; i++) {
	uint64_t m = rp->t[i].a;
	while (m) {
	    j = __builtin_ctzll(m);
	    m &= m - 1;
	    rp->col[j].cnt++;
	}
    }
    for (j = 0, k = 0; j < rp->ncol; j++) {
	rp->col[j].off = k;
	k += rp->col[j].cnt;
	rp->col[j].cnt = 0;
    }
    for (i = 0; i < rp->n; i++) {
	uint64_t m = rp->t[i].a;
	while (m) {
	    j = __builtin_ctzll(m);
	    m &= m - 1;
	    rp->cterm[rp->col[j].off + rp->col[j].cnt++] = i;
	}
    }
    return 0;
}

static void pb_free(pbrule_t* rp)
{
    if (rp->eq) {
	if (rp->col) VARP_FREE(rp->col);
	if (rp->cterm) VARP_FREE(rp->cterm);
    }
    VARP_FREE(rp);
}

// Watch the rule: an equality both ways and its guard.  -1 out of memory.
static int pb_watch(varp_t* vp, pbrule_t* rp)
{
    uint32_t i;
    for (i = 0; i < rp->n; i++) {
	if (pbwatch_push(vp, rp->t[i].l, rp, rp->t[i].a) < 0)
	    return -1;
	if (rp->eq &&
	    (pbwatch_push(vp, neg_l(rp->t[i].l), rp, rp->t[i].a | PBW_TRUE) < 0))
	    return -1;
    }
    if (rp->eq && (rp->g != LIT_TRUE) && (rp->g != LIT_FALSE)) {
	if ((pbwatch_push(vp, rp->g, rp, 0) < 0) ||
	    (pbwatch_push(vp, neg_l(rp->g), rp, PBW_TRUE) < 0))
	    return -1;
    }
    return 0;
}

// Store and watch the rule; its terms are normalised and sorted.
// -1 out of memory.
static int pb_install(varp_t* vp, pbrule_t* rp)
{
    rp->rix = dynvar_size(vp->rules);
    if (dynvar_append(vp->rules, &rp) < 0)
	return -1;
    if (pb_watch(vp, rp) < 0)
	return -1;
    pb_slack(vp, rp);
    return 0;
}

static void pb_unwatch(varp_t* vp, pbrule_t* rp)
{
    uint32_t i;
    for (i = 0; i < rp->n; i++) {
	pbwatch_remove(vp, rp, rp->t[i].l);
	if (rp->eq) pbwatch_remove(vp, rp, neg_l(rp->t[i].l));
    }
    if (rp->eq && (rp->g != LIT_TRUE) && (rp->g != LIT_FALSE)) {
	pbwatch_remove(vp, rp, rp->g);
	pbwatch_remove(vp, rp, neg_l(rp->g));
    }
}

// What the rule says now: 0 a conflict (slack below c), else 1 with
// the terms the slack cannot spare implied true at the current level
static int pb_check(varp_t* vp, pbrule_t* rp)
{
    uint64_t room;
    uint32_t j;
    if (rp->eq)
	return pb_eq_propagate(vp, rp, vp->level, 0);
    if (rp->slack < rp->c)
	return 0;
    room = rp->slack - rp->c;
    for (j = 0; (j < rp->n) && (rp->t[j].a > room); j++) {
	lit_t l = rp->t[j].l;
	if (get_value(vp, l) == I_UNDEF)
	    put_l(vp, l, I_TRUE, MAKE_PB_CIX(rp->rix), vp->level);
    }
    return 1;
}

// Substitution [X/Y] in the rules (subst below rewrites the clauses):
// every rule with a term or guard over Y gets X there, is merged
// again (X may be a term already), saturated and sorted (a >= rule),
// given its columns again (an equality), watched and counted again
// and checked.  A rule the merge decides goes: a >= rule that holds,
// an equality whose guard is bound.  0 when it all contradicts (a
// rule nothing can satisfy, or the check conflicts), else 1.  Both
// X and Y are undecided here, at level 0.
static int pb_subst(varp_t* vp, lit_t xl, lit_t yl)
{
    lit_t ls[2] = { yl, neg_l(yl) };
    int k;
    for (k = 0; k < 2; k++) {
	literal_t* lp = l2ll(vp, ls[k]);
	while (lp->npws > 0) {
	    pbrule_t* rp = lp->pws[0].rp;
	    uint32_t i, m;
	    int64_t c;
	    uint64_t sum = 0;
	    pb_unwatch(vp, rp);              // every entry of the rule, both lists
	    for (i = 0; i < rp->n; i++) {
		if (L_VAR(rp->t[i].l) == L_VAR(yl))
		    rp->t[i].l = (rp->t[i].l == yl) ? xl : neg_l(xl);
	    }
	    if (rp->eq && (rp->g != LIT_TRUE) && (rp->g != LIT_FALSE) &&
		(L_VAR(rp->g) == L_VAR(yl)))
		rp->g = (rp->g == yl) ? xl : neg_l(xl);
	    m = rp->n;
	    c = (int64_t) rp->c;
	    pb_merge(rp->t, &m, &c);
	    rp->n = m;
	    for (i = 0; i < m; i++)
		sum += rp->t[i].a;
	    if (!rp->eq) {
		if (c <= 0) {                     // holds
		    vp->rules[rp->rix] = NULL;
		    pb_free(rp);
		    continue;
		}
		for (i = 0; i < m; i++)
		    if (rp->t[i].a > (uint64_t)c) rp->t[i].a = (uint64_t)c;
		sum = 0;
		for (i = 0; i < m; i++)
		    sum += rp->t[i].a;
		if (sum < (uint64_t)c)
		    return 0;                     // cannot hold
		rp->c = (uint64_t) c;
		qsort(rp->t, m, sizeof(pbterm_t), pb_cmp_coef);
	    }
	    else {
		int decided = 0;
		ival_t gval = I_UNDEF;
		if ((c < 0) || ((uint64_t)c > sum)) { decided = 1; gval = I_FALSE; }
		else if (m == 0) { decided = 1; gval = (c == 0) ? I_TRUE : I_FALSE; }
		if (decided) {
		    lit_t g = rp->g;
		    vp->rules[rp->rix] = NULL;
		    pb_free(rp);
		    if (g == LIT_TRUE) { if (gval == I_FALSE) return 0; }
		    else if (g == LIT_FALSE) { if (gval == I_TRUE) return 0; }
		    else {
			ival_t v = get_value(vp, g);
			if (v == I_UNDEF) put_l(vp, g, gval, CLAUSE_NONE, 0);
			else if (v != gval) return 0;
		    }
		    continue;
		}
		rp->c = (uint64_t) c;
		qsort(rp->t, m, sizeof(pbterm_t), pb_cmp_coef);
		if (rp->col) VARP_FREE(rp->col);
		if (rp->cterm) VARP_FREE(rp->cterm);
		rp->col = NULL;
		rp->cterm = NULL;
		if (pb_columns(rp) < 0)
		    return 0;
	    }
	    if (pb_watch(vp, rp) < 0)
		return 0;
	    pb_slack(vp, rp);
	    if (!pb_check(vp, rp))
		return 0;
	}
    }
    return 1;
}

// The rules of the original, watched and counted over the clone's
// values (the bindings are copied before this)
static int pb_clone(varp_t* vp, varp_t* vp0)
{
    size_t n = dynvar_size(vp0->rules);
    size_t i;
    for (i = 0; i < n; i++) {
	pbrule_t* rp0 = vp0->rules[i];
	pbrule_t* rp;
	if (rp0 == NULL) {
	    rp = NULL;
	    if (dynvar_append(vp->rules, &rp) < 0)
		return -1;
	    continue;
	}
	rp = VARP_ALLOC(sizeof(pbrule_t) + rp0->n*sizeof(pbterm_t));
	if (rp == NULL)
	    return -1;
	memcpy(rp, rp0, sizeof(pbrule_t) + rp0->n*sizeof(pbterm_t));
	rp->conflict = 0;
	if (rp->eq) {
	    rp->col = NULL;
	    rp->cterm = NULL;
	    if (pb_columns(rp) < 0)
		return -1;
	}
	if (pb_install(vp, rp) < 0)
	    return -1;
    }
    return 0;
}

static int pb_cmp_var(const void* a, const void* b)
{
    lit_t la = ((const pbterm_t*)a)->l, lb = ((const pbterm_t*)b)->l;
    return (INDEX(la) < INDEX(lb)) ? -1 : (INDEX(la) > INDEX(lb)) ? 1 : 0;
}

static int pb_cmp_coef(const void* a, const void* b)
{
    uint64_t aa = ((const pbterm_t*)a)->a, ab = ((const pbterm_t*)b)->a;
    return (aa > ab) ? -1 : (aa < ab) ? 1 : 0;
}

//
// add_rule(vp, [{A1,L1}, ..., {An,Ln}], C): sum Ai*Li >= C
//
// Any signs and any literal.  Normalised here: a negative coefficient
// moves to the negated literal (a*l = a - a*!l), a literal with a
// value at level 0 or a constant folds into the bound, a variable
// twice is one term, a coefficient above the bound is the bound
// (saturation).  Then true: the bound is at most 0, or the one term
// left is bound true; false: the coefficients cannot reach it; a
// clause when every coefficient is the bound (one true term is
// enough) -- add_clause does it.  Else the rule is stored and checked:
// {true, Rix}, or {false, Rix} when the values as they are violate it.
//
// one term a variable: a*l + a'*l is (a+a')*l, a*l + b*!l is min(a,b)
// off the bound and |a-b| on the larger's literal; a term with
// nothing left goes
static void pb_merge(pbterm_t* t, uint32_t* mp, int64_t* cp)
{
    uint32_t m = *mp, i, j;
    int64_t c = *cp;
    if (m > 1) {
	qsort(t, m, sizeof(pbterm_t), pb_cmp_var);
	j = 0;
	for (i = 1; i < m; i++) {
	    if (INDEX(t[i].l) != INDEX(t[j].l)) {
		t[++j] = t[i];
	    }
	    else if (t[i].l == t[j].l) {
		t[j].a += t[i].a;
	    }
	    else {
		uint64_t a = t[j].a, b = t[i].a;
		if (a >= b) { t[j].a = a - b; c -= b; }
		else { t[j].l = t[i].l; t[j].a = b - a; c -= a; }
	    }
	}
	m = j + 1;
	for (i = 0, j = 0; i < m; i++)
	    if (t[i].a > 0) t[j++] = t[i];
	m = j;
    }
    *mp = m;
    *cp = c;
}

// The terms of a rule from the list [{A, L}], normalised: a negative
// coefficient moves to the negated literal, a constant or a fact
// folds into the bound, a variable twice is one term.  *tp is
// allocated, *mp the count, *cp the bound moved along.  0, or -1 for a
// bad argument, -2 out of memory.
static int pb_terms(ErlNifEnv* env, varp_t* vp, ERL_NIF_TERM list,
		    pbterm_t** tp, uint32_t* mp, int64_t* cp)
{
    unsigned int n;
    ERL_NIF_TERM head;
    int64_t c = *cp;
    pbterm_t* t;
    uint32_t m = 0;

    if (!enif_get_list_length(env, list, &n))
	return -1;
    if ((t = VARP_ALLOC((n+1)*sizeof(pbterm_t))) == NULL)
	return -2;
    while (enif_get_list_cell(env, list, &head, &list)) {
	int arity;
	const ERL_NIF_TERM* elem;
	ErlNifSInt64 a;
	lit_t l;
	if (!enif_get_tuple(env, head, &arity, &elem) || (arity != 2) ||
	    !enif_get_int64(env, elem[0], &a) ||
	    !vif_get_lit(env, vp, elem[1], &l)) {
	    VARP_FREE(t);
	    return -1;
	}
	if (a == 0)
	    continue;
	if (a < 0) {                     // a*l = a - a*!l
	    a = -a;
	    l = neg_l(l);
	    c += a;
	}
	// coefficients to 2^62 and the bound within 2^62 either way:
	// what is bigger is for the circuits (varp_linear falls back)
	if ((a > (1LL << 62)) || (c > (1LL << 62)) || (c < -(1LL << 62))) {
	    VARP_FREE(t);
	    return -1;
	}
	if (l == LIT_TRUE) { c -= a; continue; }
	if (l == LIT_FALSE) continue;
	if (vp->var_lev[INDEX(l)].level == 0) {   // a fact
	    ival_t v = get_value(vp, l);
	    if (v == I_TRUE) { c -= a; continue; }
	    if (v == I_FALSE) continue;
	}
	t[m].l = l;
	t[m].a = (uint64_t) a;
	m++;
    }

    pb_merge(t, &m, &c);
    *tp = t;
    *mp = m;
    *cp = c;
    return 0;
}

static ERL_NIF_TERM varp_add_rule(ErlNifEnv* env, int argc,
				  const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    ErlNifSInt64 c;
    pbterm_t* t;
    uint32_t m = 0, i;
    uint64_t sum;
    pbrule_t* rp;
    ERL_NIF_TERM ret;
    int r;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!enif_get_int64(env, argv[2], &c))
	return enif_make_badarg(env);
    if ((r = pb_terms(env, vp, argv[1], &t, &m, &c)) < 0)
	return (r == -2) ? enif_raise_exception(env, ATOM(memory_limit))
	    : enif_make_badarg(env);

    if (c <= 0) {
	VARP_FREE(t);
	return enif_make_boolean(env, true);
    }
    sum = 0;
    for (i = 0; i < m; i++) {
	if (t[i].a > (uint64_t)c)
	    t[i].a = (uint64_t)c;             // saturation
	if (t[i].a > ((1ULL << 63) - sum)) {  // the sum must stay below 2^63
	    VARP_FREE(t);
	    return enif_make_badarg(env);
	}
	sum += t[i].a;
    }
    if (sum < (uint64_t)c) {
	VARP_FREE(t);
	return enif_make_boolean(env, false);
    }
    vp->caller_env = env;
    if (m == 1) {                             // the term must be true
	put_l(vp, t[0].l, I_TRUE, CLAUSE_NONE, 0);
	VARP_FREE(t);
	vp->caller_env = NULL;
	return enif_make_boolean(env, true);
    }
    for (i = 0; (i < m) && (t[i].a == (uint64_t)c); i++)
	;
    if (i == m) {                             // a clause: one term is enough
	cix_t cix;
	dynvar_resize(vp->tlit, m);
	for (i = 0; i < m; i++)
	    vp->tlit[i] = t[i].l;
	VARP_FREE(t);
	if ((cix = add_clause_array(vp, DELTA, vp->tlit, m, true)) == CLAUSE_NONE)
	    ret = enif_raise_exception(env, ATOM(memory_limit));
	else if (cix == CLAUSE_TRUE)
	    ret = enif_make_boolean(env, true);
	else if (cix == CLAUSE_FALSE)
	    ret = enif_make_boolean(env, false);
	else {
	    int r = clause_install(vp, get_clause(vp,cix));
	    ret = (r < 0) ? enif_make_badarg(env)
		: enif_make_tuple2(env, enif_make_boolean(env, r == 1),
				   make_cix(env, cix));
	}
	vp->caller_env = NULL;
	return ret;
    }
    qsort(t, m, sizeof(pbterm_t), pb_cmp_coef);
    if ((rp = VARP_ALLOC(sizeof(pbrule_t) + m*sizeof(pbterm_t))) == NULL) {
	VARP_FREE(t);
	vp->caller_env = NULL;
	return enif_raise_exception(env, ATOM(memory_limit));
    }
    rp->n = m;
    rp->c = (uint64_t) c;
    rp->conflict = 0;
    rp->eq = 0;
    rp->g = LIT_TRUE;
    rp->ncol = 0;
    rp->nundef = 0;
    rp->sum = 0;
    rp->col = NULL;
    rp->cterm = NULL;
    memcpy(rp->t, t, m*sizeof(pbterm_t));
    VARP_FREE(t);
    if (pb_install(vp, rp) < 0) {
	vp->caller_env = NULL;
	return enif_raise_exception(env, ATOM(memory_limit));
    }
    ret = enif_make_tuple2(env, enif_make_boolean(env, pb_check(vp, rp)),
			   enif_make_uint(env, rp->rix));
    vp->caller_env = NULL;
    return ret;
}

//
// add_eq_rule(vp, [{A1,L1}, ..., {An,Ln}], C, G): G <-> sum Ai*Li = C
//
// Normalised as add_rule's terms are, no saturation (an equality
// keeps its coefficients).  A guard that is a fact is a constant; a
// sum whose bounds decide the equality binds the guard (or is true /
// false for an assertion) and stores nothing; else the rule is
// stored with the column propagator and checked: {Ok, Rix}.
//
static ERL_NIF_TERM varp_add_eq_rule(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    ErlNifSInt64 c;
    pbterm_t* t;
    uint32_t m = 0, i;
    uint64_t sum;
    pbrule_t* rp;
    lit_t g;
    ERL_NIF_TERM ret;
    int r;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!enif_get_int64(env, argv[2], &c))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[3], &g))
	return enif_make_badarg(env);
    if ((g != LIT_TRUE) && (g != LIT_FALSE) &&
	(vp->var_lev[INDEX(g)].level == 0)) {
	ival_t v = get_value(vp, g);
	if (v == I_TRUE) g = LIT_TRUE;
	else if (v == I_FALSE) g = LIT_FALSE;
    }
    if ((r = pb_terms(env, vp, argv[1], &t, &m, &c)) < 0)
	return (r == -2) ? enif_raise_exception(env, ATOM(memory_limit))
	    : enif_make_badarg(env);
    sum = 0;
    for (i = 0; i < m; i++) {
	if (t[i].a > ((1ULL << 63) - sum)) {  // the sum must stay below 2^63
	    VARP_FREE(t);
	    return enif_make_badarg(env);
	}
	sum += t[i].a;
    }
    vp->caller_env = env;
    if ((c < 0) || ((uint64_t)c > sum)) {       // never c
	VARP_FREE(t);
	if (g == LIT_TRUE) ret = enif_make_boolean(env, false);
	else {
	    if (g != LIT_FALSE) put_l(vp, g, I_FALSE, CLAUSE_NONE, 0);
	    ret = enif_make_boolean(env, true);
	}
	vp->caller_env = NULL;
	return ret;
    }
    if (m == 0) {                               // 0 = c, c is 0
	VARP_FREE(t);
	if (g == LIT_FALSE) ret = enif_make_boolean(env, false);
	else {
	    if (g != LIT_TRUE) put_l(vp, g, I_TRUE, CLAUSE_NONE, 0);
	    ret = enif_make_boolean(env, true);
	}
	vp->caller_env = NULL;
	return ret;
    }
    if ((g == LIT_TRUE) && ((c == 0) || ((uint64_t)c == sum))) {
	ival_t v = (c == 0) ? I_FALSE : I_TRUE;  // every term decided
	for (i = 0; i < m; i++)
	    put_l(vp, t[i].l, v, CLAUSE_NONE, 0);
	VARP_FREE(t);
	vp->caller_env = NULL;
	return enif_make_boolean(env, true);
    }
    qsort(t, m, sizeof(pbterm_t), pb_cmp_coef);
    if ((rp = VARP_ALLOC(sizeof(pbrule_t) + m*sizeof(pbterm_t))) == NULL) {
	VARP_FREE(t);
	vp->caller_env = NULL;
	return enif_raise_exception(env, ATOM(memory_limit));
    }
    rp->n = m;
    rp->c = (uint64_t) c;
    rp->conflict = 0;
    rp->eq = 1;
    rp->g = g;
    rp->col = NULL;
    rp->cterm = NULL;
    memcpy(rp->t, t, m*sizeof(pbterm_t));
    VARP_FREE(t);
    if ((pb_columns(rp) < 0) || (pb_install(vp, rp) < 0)) {
	vp->caller_env = NULL;
	return enif_raise_exception(env, ATOM(memory_limit));
    }
    ret = enif_make_tuple2(env, enif_make_boolean(env, pb_check(vp, rp)),
			   enif_make_uint(env, rp->rix));
    vp->caller_env = NULL;
    return ret;
}

//
// get_rule(vp, Rix) -> #{terms => [{A,L}], c => C, slack => S} | false
//
static ERL_NIF_TERM varp_get_rule(ErlNifEnv* env, int argc,
				  const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    unsigned int rix;
    pbrule_t* rp;
    ERL_NIF_TERM list, map;
    int i;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!enif_get_uint(env, argv[1], &rix))
	return enif_make_badarg(env);
    if ((rp = get_rule(vp, rix)) == NULL)
	return enif_make_boolean(env, false);
    list = enif_make_list(env, 0);
    for (i = (int)rp->n - 1; i >= 0; i--)
	list = enif_make_list_cell(
	    env, enif_make_tuple2(env, enif_make_uint64(env, rp->t[i].a),
				  external_l(env, rp->t[i].l)), list);
    map = enif_make_new_map(env);
    enif_make_map_put(env, map, enif_make_atom(env, "terms"), list, &map);
    enif_make_map_put(env, map, enif_make_atom(env, "c"),
		      enif_make_uint64(env, rp->c), &map);
    enif_make_map_put(env, map, enif_make_atom(env, "slack"),
		      enif_make_uint64(env, rp->slack), &map);
    if (rp->eq) {
	enif_make_map_put(env, map, enif_make_atom(env, "eq"),
			  enif_make_boolean(env, true), &map);
	enif_make_map_put(env, map, enif_make_atom(env, "g"),
			  external_l(env, rp->g), &map);
	enif_make_map_put(env, map, enif_make_atom(env, "sum"),
			  enif_make_uint64(env, rp->sum), &map);
	enif_make_map_put(env, map, enif_make_atom(env, "undef"),
			  enif_make_uint(env, rp->nundef), &map);
	enif_make_map_put(env, map, enif_make_atom(env, "columns"),
			  enif_make_uint(env, rp->ncol), &map);
    }
    return map;
}

//
// del_rule(vp, Rix) -> true | false: unwatched and gone, its index a hole
//
static ERL_NIF_TERM varp_del_rule(ErlNifEnv* env, int argc,
				  const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    unsigned int rix;
    pbrule_t* rp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!enif_get_uint(env, argv[1], &rix))
	return enif_make_badarg(env);
    if ((rp = get_rule(vp, rix)) == NULL)
	return enif_make_boolean(env, false);
    pb_unwatch(vp, rp);
    vp->rules[rix] = NULL;
    pb_free(rp);
    return enif_make_boolean(env, true);
}

//
// rule_count(vp) -> the next rule index (deleted ones leave holes)
//
static ERL_NIF_TERM varp_rule_count(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    return enif_make_uint(env, (unsigned) dynvar_size(vp->rules));
}

//
// add_clause(vp, [x1, ..., xn])
// add_clause(vp, [x1, ..., xn], si)
//
static ERL_NIF_TERM varp_add_clause(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int len;
    int si = DELTA;
    cix_t cix;
    ERL_NIF_TERM ret;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_load_tlit(env, vp, &len, argv[1]))
    	return enif_make_badarg(env);
    if (argc == 3) {
	if (!vif_get_si(env, argv[2], &si))
	    return enif_make_badarg(env);
    }
    
    vp->caller_env = env;
    if ((cix = add_clause_array(vp,si,vp->tlit,len,true)) == CLAUSE_NONE)
	ret = enif_raise_exception(env, ATOM(memory_limit));
    else if (cix == CLAUSE_TRUE)
	ret = enif_make_boolean(env, true);
    else if (cix == CLAUSE_FALSE)
	ret = enif_make_boolean(env, false);
    else {
	switch (clause_install(vp, get_clause(vp,cix))) {
	case 0:
	    ret = enif_make_tuple2(env,enif_make_boolean(env, false),
				   make_cix(env,cix));
	    break;
	case 1:
	    ret = enif_make_tuple2(env,enif_make_boolean(env, true),
				   make_cix(env,cix));
	    break;
	default:
	    ret = enif_make_badarg(env);
	    break;
	}
    }
    vp->caller_env = NULL;
    return ret;
}

//
// find_clause(vp, [x1, ..., xn]) -> index | false
//
static ERL_NIF_TERM varp_find_clause(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int len;
    cix_t cix;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_load_tlit(env, vp, &len, argv[1]))
	return enif_make_badarg(env);
    len = norm_clause_array(vp, vp->tlit, len, true);
    if ((cix = clause_find(vp, vp->tlit, len)) == CLAUSE_NONE)
	return enif_make_boolean(env, false);
    return enif_make_int(env, (int)cix);
}

//
// compress_clause(vp,ClauseIndex::integer()|[integer()]) ->
//  binary().
//
static ERL_NIF_TERM varp_compress_clause(ErlNifEnv* env, int argc,
					 const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    cix_t  cix;
    clause_t* cp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_cix(env, vp, argv[1], &cix)) {
	unsigned int len;
	if (!enif_get_list_length(env, argv[1], &len))
	    return enif_make_badarg(env);
	else {
	    int csize = len;
	    ERL_NIF_TERM r;

	    STK_BEGIN(ERL_NIF_TERM, elem, csize) {
		STK_BEGIN(uint8_t, buffer, 5*csize+1) {
		    unsigned char* binptr;
		    int x;
		    int i;
		    int n = 0;

		    if (!enif_get_list(env, argv[1], &csize, elem)) {
			r = enif_make_badarg(env);
			STK_LEAVE(buffer);
		    }
		    for (i = 0; i < csize; i++) {
			if (!enif_get_int(env, elem[i], &x) || (x == 0)) {
			    r = enif_make_badarg(env);
			    STK_LEAVE(buffer);
			}
			n += compress_int(x, &buffer[n]);
		    }
		    buffer[n++] = 0;
		    binptr = enif_make_new_binary(env, n, &r);
		    memcpy(binptr, buffer, n);
		} STK_END(buffer);
	    } STK_END0(elem);
	    return r;
	}
    }
    else {
	ERL_NIF_TERM bin;

	if ((cp = get_clause(vp, cix)) == NULL) {
	    enif_make_new_binary(env, 0, &bin);
	}
	else {
	    lit_t* lit = cp->lit;
	    size_t csize = cp->size;
	    STK_BEGIN(uint8_t, buffer1, 5*csize+1) {
		unsigned char* binptr;
		int n = 0;
		int i;

		for (i = 0; i < (int)csize; i++) {
		    int x = export_l(lit[i]);
		    n += compress_int(x, &buffer1[n]);
		}
		buffer1[n++] = 0;
		binptr = enif_make_new_binary(env, n, &bin);
		memcpy(binptr, buffer1, n);
	    } STK_END0(buffer1);
	}
	return bin;
    }
}

#define BUMP_RANK  -4  // bump implication clause number of steps
#define BUMP_LOG10 -3  // bump value = log10(<number-of-variables>)
#define BUMP_LOG2  -2  // bump value = log2(<number-of-variables>)
#define BUMP_NEXT  -1  // move variable as next unbound
#define BUMP_NONE   0


static int get_bump(ErlNifEnv* env, varp_t* vp, ERL_NIF_TERM arg, int* bumpp)
{
    int bump;
    double bumpf;
    size_t nvars = dynvar_size(vp->var_map)-1;
    
    if (enif_get_int(env, arg, &bump)) {
	if (bump < 0)
	    return 0;	
    }
    else if (enif_get_double(env, arg, &bumpf)) {
	if (bumpf < 0.0)
	    return 0;
	else if ((bumpf >= 0.0) && (bumpf < 1.0))
	    bump = nvars*bumpf;
	else
	    bump = round(bumpf);
    }
    else if (EQUAL_KEY(env, next, arg))
	bump = BUMP_NEXT;
    else if (EQUAL_KEY(env, log2, arg))
	bump = BUMP_LOG2;
    else if (EQUAL_KEY(env, log10, arg))
	bump = BUMP_LOG10;
    else if (EQUAL_KEY(env, rank, arg))
	bump = BUMP_RANK;
    else if (EQUAL_KEY(env, none, arg))
	bump = BUMP_NONE;
    else
	return 0;
    *bumpp = bump;
    return 1;
}

static void variable_bump(varp_t* vp, variable_t* var, int bump)
{
    size_t nvars;
    
    if (!vp->opt.vsids)
	return;
    if (bump == BUMP_NONE)
	return;
    switch(get_vv(vp, var)) {
    case I_UNDEF: break;
    case I_TRUE:
    case I_FALSE:
	if (vp->var_lev[var->ix].level == 0) return;
	break;
    case I_BOUND:
    default: return;
    }
    if (vp->opt.decay > 0.0) {
	heap_bump(vp, var);
	return;
    }
    nvars = dynvar_size(vp->var_map)-1;

    if (bump < 0) {
	cix_t cix;
	switch(bump) {
	case BUMP_RANK:
	    bump = 0;
	    cix = vp->var_lev[var->ix].implication_clause;
	    if (cix != CLAUSE_NONE) {
		clause_t* cp = get_clause(vp, cix);
		if (cp != NULL)
		    bump = cp->size;
	    }
	    break;
	case BUMP_LOG10:
	    bump = log10((double) nvars);
	    break;
	case BUMP_LOG2:
	    bump = log2((double) nvars);
	    break;
	case BUMP_NEXT:
	    bump = nvars;
	    break;
	default:
	    return;
	}
    }

#if defined(DUMP_ORDER)
    enif_fprintf(stdout, "bump variable %s@%d\r\n",
		 format_variable(var), vp->level);
    dump_order("bump-before", vp);
#endif
    if ((bump == BUMP_NONE) || (bump < 0))
	return;    
    else if (bump >= (int)nvars) {
	order_move_before_top(vp, var);
	return;
    }
    else {
	variable_t* anchor = var;

	// FIXME accelerate this
	while (bump-- && !cdlist_is_first(&vp->order_list, anchor)) {
#if defined(DUMP_ORDER)
	    enif_fprintf(stdout, "bump: swap %s\r\n", format_variable(anchor));
#endif
	    anchor = cdlist_prev(anchor);
	}

	if (var != anchor) {
	    order_remove(vp, var);
#if defined(DUMP_ORDER)
	    enif_fprintf(stdout, "bump: insert %s before %s%s\r\n",
			 format_variable(var),
			 (cdlist_is_first(&vp->order_list, anchor) ?
			  "FIRST " : ""),
			 format_variable(anchor));
#endif
	    order_insert_before(vp, anchor, var);
	}
    }
#if defined(DUMP_ORDER)
    dump_order("bump-after", vp);
#endif
    ASSERT(valid_order(vp));
}

static ERL_NIF_TERM varp_conflict(ErlNifEnv* env, int argc,
				  const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int i,j;
    int level;
    int bump;
    cix_t cix;
    // literal_t* lp;
    int step = 0;
    lit_t u = LIT_FALSE;
    size_t size;
    uint32_t hvalue;
    clause_t* cp;
    lit_t* trail_vec;
    int pos;     // current pos in trail
    lit_t* lit;
    lit_t ul;
    int len;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!get_bump(env,vp,argv[1],&bump)) {
	DBG0("bump\r\n");
	return enif_raise_exception(env, ATOM(arg1));	
    }
    
    if (vif_load_ulit(env, vp, &len, argv[2])) {
	lit = vp->ulit;
	cp = NULL;
    }
    else if (vif_get_cix(env, vp, argv[2], &cix)) {
	if ((cp = reason_clause(vp, cix, LIT_NONE)) == NULL) {
	    // DBG1("get_clause: cix=%d\r\n", cix);
	    return enif_raise_exception(env, ATOM(arg2));
	}
	lit = cp->lit;
	len = cp->size;
    }
    else {
	// DBG1("get_clause: argv[2]\\n");
	return enif_raise_exception(env, ATOM(arg2));
    }
    if (argc > 3) {
	if (!vif_get_lit(env, vp, argv[3], &u)) {
	    DBG0("lit: argv[3]\r\n");
	    return enif_raise_exception(env, ATOM(arg3));
	}
    }

    level = vp->level;
    if (vp->opt.decay > 0.0)
	vp->var_inc /= vp->opt.decay;
#ifdef PB_DEBUG
    pb_debug_check(vp, "conflict");
#endif
	
    if ((pos = vp->bnd[level].size) == 0) {
	// DBG1("0:pos=%d\r\n", pos);
	release_reason(cp);
	return enif_make_undefined(env);  // No trail
    }
    // DBG1("0:pos=%d\r\n", pos);    
    pos--;
    trail_vec = bindings(vp, &vp->bnd[level]);

    unmark_all(vp);  // must clear before use!

    dynvar_resize(vp->tlit, 0);

    while (step >= 0) {
	// conflict reason
	for (i = 0; i < len; i++) {
	    lit_t q;
	    if ((q = lit[i]) != u) { // skip unit literal!
		lit_t qv = L_VAR(q);
		int qlevel = vp->var_lev[INDEX(q)].level;
		// DBG1("q = %d, qlevel=%d\r\n", export_l(q), qlevel);
		if (!is_marked(vp, qv, VAR_MARK0) && (qlevel > 0)) {
		    variable_bump(vp, var_l(vp, qv), bump);
		    add_mark(vp, qv, VAR_MARK0);
		    if (qlevel >= level)
			step++;
		    else {
			dynvar_append(vp->tlit, &q);
		    }
		}
	    }
	}
	// DBG1("1:pos=%d\r\n", pos);
	while((pos >= 0) && !is_marked(vp, L_VAR(trail_vec[pos]), VAR_MARK0))
	    pos--;
	// DBG1("2:pos'=%d\r\n", pos);
	if (pos < 0) {
	    unmark_all(vp);
	    release_reason(cp);
	    // DBG1("trail=NULL\r\n");
	    return enif_raise_exception(env, ATOM(internal1));
	}
	ul = L_VAR(trail_vec[pos]);
	u = lit_l(vp, ul);
	if (step <= 1) {
	    u = neg_l(u);
	    dynvar_append(vp->tlit, &u);
	    // printf("UIP = %d (%s)\r\n", export_l(u), format_lit(vp, u));
	    goto make_clause;
	}
	else {
	    cix = vp->var_lev[INDEX(ul)].implication_clause;
	    release_reason(cp);   // the reason just walked, if a rule's
	    // a rule's reason is built for the literal it implied, the
	    // one on the trail here
	    if ((cix == CLAUSE_NONE) ||
		((cp = reason_clause(vp, cix, trail_vec[pos])) == NULL)) {
		unmark_all(vp);
		return enif_raise_exception(env, ATOM(internal2));
	    }
	    if (!cp->pbtmp)
		cp->stamp = vp->counter[BCP_COUNTER]; // timestamp clause
	    lit = cp->lit;
	    len = cp->size;
	    clr_marks(vp, ul, VAR_MARK0);
	    pos--;
	    step--;
	}
    }

make_clause:
    unmark_all(vp);
    release_reason(cp);
    cp = NULL;
    // printf("tlit.size = %ld\r\n", dynvar_size(vp->tlit));
    size = norm_clause_array(vp, vp->tlit, dynvar_size(vp->tlit), false);
    // printf("size = %ld\r\n", size);

    if (vp->tlit[size-1] == LIT_TRUE)
	return enif_make_boolean(env, true);

    if (size == 1) {  // unit
	if (vp->tlit[0] == LIT_FALSE)
	    return enif_make_boolean(env, false);
    }
    hvalue = literal_array_hash(vp, vp->tlit, size);
    // check if this clause already exist in alpha
    if ((cix=clauseset_find(vp,vp->tlit,size,ALPHA,hvalue)) != CLAUSE_NONE) 
	return enif_make_undefined(env);  // It is a copy
    if ((cp = clause_alloc(vp, ALPHA, size)) == NULL) {
	DBG0("clause alloc alpha size=%ld\r\n", size);
	return enif_raise_exception(env, ATOM(memory_limit));
    }

    // copy clause but swap in lit[0]=UIP
    j = 0;
    cp->lit[j++] = u;
    for (i = 0; i < (int)size; i++) {
	lit_t v;
	if ((v = vp->tlit[i]) != u)
	    cp->lit[j++] = v;
    }
    if ((cix = clause_insert(vp, ALPHA, cp, hvalue)) == CLAUSE_NONE) {
	DBG0("insert alpha size=%ld\r\n", size);
	return enif_raise_exception(env, ATOM(memory_limit));
    }
    return make_cix(env, cix);
}


static void clause_remove(varp_t* vp, clause_t* cp)
{
    if (cp != NULL) {
	clause_unlink(vp, cp);
	clause_free(vp, cp);
    }
}

// Move clause from one clause set to another,
// right now only ALPHA => GAMMA is possible!
static ERL_NIF_TERM varp_move_clause(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    cix_t cix, cix0;
    clause_t* cp;
    int si, si0;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_cix(env, vp, argv[1], &cix0))
	return enif_make_badarg(env);
    if (!vif_get_si(env, argv[2], &si))
	return enif_make_badarg(env);
    if ((cp = get_clause(vp, cix0)) == NULL)
	return enif_make_badarg(env);
    si0 = GET_SI(cix0);
    if ((si != GAMMA) || (si0 != ALPHA))
	return enif_make_badarg(env);

    if (cp->size == 1) {
	lit_t xp = cp->lit[0];
	
	clause_free(vp, cp);
	clauseset_plug_hole(vp, si0, GET_IX(cix0));

	if (!bind_lit(vp, xp, I_TRUE))
	    enif_make_boolean(env, false);
	return enif_make_boolean(env, true);
    }

    cix = clause_insert(vp, si, cp, cp->hvalue);
    set_clause(vp, cix0, NULL);  // kill original position
    vp->cnum[si0]--;             // must decrement
    clauseset_plug_hole(vp, si0, GET_IX(cix0));

    ASSERT(cp == get_clause(vp, cix));

    // setup TWL etc
    switch (clause_install(vp, cp)) {
    case 0:
	return enif_make_tuple2(env,enif_make_boolean(env, false),make_cix(env,cix));
    case 1:
	return enif_make_tuple2(env,enif_make_boolean(env, true),
				make_cix(env,cix));
    default:
	return enif_make_badarg(env);
    }
}

// delete a clause by index or literal list/tuple
static ERL_NIF_TERM varp_del_clause(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    cix_t cix = CLAUSE_NONE;
    clause_t* cp;
    int si;
    int ix;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_cix(env, vp, argv[1], &cix)) {
	int len;
	if (!vif_load_tlit(env, vp, &len, argv[1]))
	    return enif_make_badarg(env);
	len = norm_clause_array(vp, vp->tlit, len, true);
	if ((cix = clause_find(vp, vp->tlit, len)) == CLAUSE_NONE)
	    return enif_make_badarg(env);
    }

    si = GET_SI(cix);
    ix = GET_IX(cix);

    if ((cp = get_clause(vp,cix)) == NULL)
	return enif_make_badarg(env);

#ifdef VALIDATE_TWL
    if (cp->stamp == vp->counter[BCP_COUNTER]) {
	enif_fprintf(stdout, "deleting a new clause %d:%d\r\n",
		     si, ix);
    }
#endif

    clause_remove(vp, cp);

    ASSERT(get_clause(vp, cix) == NULL);

    clauseset_plug_hole(vp, si, ix);

    return enif_make_ok(env);
}

// may only clean clause on level 0!
static ERL_NIF_TERM varp_clean_clause(ErlNifEnv* env, int argc,
				      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    cix_t cix;
    clause_t* cp;
    lit_t* lit;
    size_t size;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_cix(env, vp, argv[1], &cix))
	return enif_make_badarg(env);
    if (vp->level != 0)
	return enif_raise_exception(env, ATOM(level));
    if ((cp = get_clause(vp,cix)) == NULL)
	return enif_make_ok(env);

    size = cp->size;
    lit  = cp->lit;

    DBG("cleanup: clause %u, size=%lu\r\n", cix, size);

    clause_unlink(vp, cp);
    if (cp->dead) goto remove;
    size = norm_clause_array(vp, lit, size, false);
    if (lit[size-1] == LIT_TRUE)
	goto remove;
    if ((size == 1) && (lit[0] == LIT_FALSE))
	goto error;
    cp->size = size;

    clause_link(vp, cp);
    return enif_make_ok(env);

remove:
    DBG("  %lu-removed\r\n", size);
    clause_free(vp, cp);
    return enif_make_ok(env);

error:
    return enif_make_badarg(env);
}

static int cmp_xref QSORT_ARGS(const void* a, const void* b,void* arg)
{
    UNUSED(arg);
    if (*((cix_t*) a) < *((cix_t*) b))
	return -1;
    else if (*((cix_t*) a) > *((cix_t*) b))
	return 1;
    return 0;
}

static inline void remap_cix(cix_t* cip, const char* tag,
			     int si, int* remap, int n)
{
    UNUSED(n);
    UNUSED(tag);
    cix_t cix = *cip;
    if ((cix != CLAUSE_NONE) && (GET_SI(cix) == si)) {
	int i = GET_IX(cix);
	ASSERT(i < n);
	DBG0("remap %s si=%d, %d => %d\r\n", tag, si, i, remap[i]);
	*cip = MAKE_CIX(si, remap[i]);
    }
}

// use remap (reverse map) to update cix in cross reference after
// sorting clauses.
static void xref_remap(literal_t* lp, int si, int* remap, int n)
{
    cix_t* xptr0 = dynarray_element(lp->xref, 0);
    cix_t* xptr = xptr0;
    size_t len0  = dynarray_size(lp->xref);
    size_t len = len0;

    while(len--) {
	remap_cix(xptr, "xref", si, remap, n);
	xptr++;
    }
    // must sort for subst to work!
    QSORT(xptr0, len0, sizeof(cix_t), cmp_xref, NULL);
}

static void hashtab_remap(varp_t* vp,int i,int si,int* remap,int n)
{
    slist_iter_t iter;

    slist_iter_init(&iter, &vp->hashtab[i]);
    while(!slist_iter_eol(&iter)) {
	hlink_t* hp = slist_iter_current(&iter);
	remap_cix(&hp->cix, "hash", si, remap, n);
	slist_iter_next(&iter);
    }
}

// del unused clauses is used for garbage collection and may
// only be called during a restart. i.e no bindings may be present
// so level must be = 0
// cmp_use sort according to falling bcp_counter stamp
// so that the newest and recently used clauses are sorted
// first.
static int cmp_stamp QSORT_ARGS(const void* a, const void* b,void* arg)
{
    UNUSED(arg);
    clause_t* ca = *(clause_t**)a;
    clause_t* cb = *(clause_t**)b;

    if (ca == NULL) {
	if (cb == NULL) return 0;
	return 1;
    }
    else if (cb == NULL)
	return  -1;
    else  if (cb->stamp < ca->stamp) return -1;
    else if (cb->stamp > ca->stamp) return 1;
    return 0;
}

void print_clauseset(varp_t* vp, int si, size_t n)
{
    int i;

    for (i = 0; i < (int)n; i++) {
	clause_t* cp;
	if ((cp = vp->clauseset[si][i]) == NULL) {
	    cix_t cix = cp->cix;
	    enif_fprintf(stdout, "%8d %d:%d (stamp=%ld) = NULL\n",
			 i, GET_SI(cix), GET_IX(cix), cp->stamp);
	}
	else {
	    enif_fprintf(stdout, "%8d", i);
	    print_clause(vp, "", cp);
	}
    }
}

//
// Sort and "compact" clause put all "holes" (NULL clauses)
// at the end and update cnum to match cleanup
//
static ERL_NIF_TERM varp_clauseset_sort(ErlNifEnv* env, int argc,
					const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int i;
    int si;
    int n;
    clause_t** cm;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_si(env, argv[1], &si))
	return enif_make_badarg(env);
    if (vp->level != 0)
	return enif_raise_exception(env, ATOM(level));

    if ((n=(int)dynvec_size(vp->clauseset, si)) == 0)
	return enif_make_ok(env);

    cm = vp->clauseset[si];

    QSORT(cm, n, sizeof(clause_t*), cmp_stamp, vp);

//    enif_fprintf(stdout, "SORTED clauses si=%d\n", si);
//    print_clauseset(vp, si, n);

    STK_BEGIN(int, rmap, n) {
	int h = 0;
	int m;

	h = clauseset_plug_hole(vp, si, n-1);
	m = n - h;

	for (i = 0; i < m; i++) {
	    int j = GET_IX(cm[i]->cix);   // the old clause index
	    rmap[j] = i;                  // point to new index
	    cm[i]->cix = MAKE_CIX(si,i);  // set the new index
	}

	if (vp->opt.xref) {
	    size_t vn = dynvar_size(vp->var_map);
	    for (i = 1; i < (int)vn; i++) {
		xref_remap(&vp->var_map[i]->lit[0], si, rmap, n);
		xref_remap(&vp->var_map[i]->lit[1], si, rmap, n);
	    }
	}
	if (vp->opt.hash && (si != ALPHA)) {
	    size_t hn = dynvar_size(vp->hashtab);
	    for (i = 0; i < (int)hn; i++)
		hashtab_remap(vp, i, si, rmap, n);
	}

//	enif_fprintf(stdout, "REMAPPED clauses si=%d\n", si);
//	print_clauseset(vp, si, n);
    } STK_END0(rmap);

    return enif_make_ok(env);
}

static ERL_NIF_TERM varp_clauseset_size(ErlNifEnv* env, int argc,
					const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int si;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_si(env, argv[1], &si))
	return enif_make_badarg(env);
    return enif_make_uint(env, dynvec_size(vp->clauseset,si));
}

static ERL_NIF_TERM varp_clauseset_offset(ErlNifEnv* env, int argc,
					  const ERL_NIF_TERM argv[])
{
    varp_t* vp;
    int si;
    unsigned offs;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_si(env, argv[1], &si))
	return enif_make_badarg(env);
    if (argc == 3) {
	if (!enif_get_uint(env, argv[2], &offs))
	    return enif_make_badarg(env);
	vp->coffs[si] = offs;
	return enif_make_ok(env);
    }
    return enif_make_uint(env, vp->coffs[si]);
}

static ERL_NIF_TERM varp_clauseset_first(ErlNifEnv* env, int argc,
					 const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int si;
    int n;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_si(env, argv[1], &si))
	return enif_make_badarg(env);
    if ((n = (int)dynvec_size(vp->clauseset, si)) > 0) {
	int i = vp->coffs[si];
	clause_t** cm = vp->clauseset[si];

	while(i < n) {
	    if (cm[i] != NULL) {
		return make_cix(env, MAKE_CIX(si,i));
	    }
	    i++;
	}
    }
    return enif_make_boolean(env, false);
}

// clauseset_next ignore offset!!!
// must use clauseset_first first if offset is needed
static ERL_NIF_TERM varp_clauseset_next(ErlNifEnv* env, int argc,
					const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    unsigned int cix;
    int si;
    int n;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!enif_get_uint(env, argv[1], &cix))
	return enif_make_badarg(env);
    si = GET_SI(cix);
    if ((n = (int)dynvec_size(vp->clauseset, si)) > 0) {
	clause_t** cm = vp->clauseset[si];
	int i = GET_IX(cix)+1;

	while(i < n) {
	    if (cm[i] != NULL) {
		return make_cix(env, MAKE_CIX(si,i));
	    }
	    i++;
	}
    }
    return enif_make_boolean(env, false);
}

//
// get_clause(Vp::varp()
//            ClauseIndex::integer(),
//            SkipLiteral::literl(),
//            Raw::boolean(),
//            AsTuple:boolean())->
//  [literal()] | true | false.
//
// returns
//     false      when contradictory
//     true       when clause is dead (contains true)
//     [L1...Ln]  a clause, without the Skip literal, if set.
//
static ERL_NIF_TERM varp_get_clause(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    ERL_NIF_TERM r;
    int raw = false;
    int skip = false;
    int skipped = false;
    int as_tuple = false;
    ERL_NIF_TERM skip_lit = ATOM(undefined);
    cix_t  cix;
    lit_t* lit;
    size_t csize;
    clause_t* cp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);

    if (!vif_get_cix(env, vp, argv[1], &cix))
	return enif_make_badarg(env);

    if (argc >= 3) {
	lit_t xl;
	if (vif_get_lit(env, vp, argv[2], &xl)) {
	    skip = true;
	    skip_lit = external_l(env,xl);
	}
	else if (!enif_is_undefined(env, argv[2]))
	    return enif_make_badarg(env);

	if (argc >= 4) {
	    if (!enif_get_boolean(env, argv[3], &raw))
		return enif_make_badarg(env);
	    if (argc >= 5) {
		if (!enif_get_boolean(env, argv[4], &as_tuple))
		    return enif_make_badarg(env);
	    }
	}
    }

    if (IS_PB_CIX(cix)) {
	// a rule as a reason: its sum's literals; what is false among
	// them is the reason (pb_reason), the whole is weak but sound
	pbrule_t* rp = get_rule(vp, PB_RIX(cix));
	ERL_NIF_TERM list = enif_make_list(env, 0);
	int i;
	if (rp == NULL)
	    return enif_make_badarg(env);
	for (i = (int)rp->n - 1; i >= 0; i--)
	    list = enif_make_list_cell(env, external_l(env, rp->t[i].l), list);
	return list;
    }
    if ((cp = get_clause(vp, cix)) == NULL)
	return enif_make_badarg(env);

    lit = cp->lit;
    csize = cp->size;
    r = enif_make_boolean(env, true);

    STK_BEGIN(ERL_NIF_TERM, element, csize) {
	int i, size = 0;
	for (i = 0; i < (int)csize; i++) {
	    ERL_NIF_TERM elem = external_l(env, lit[i]);
	    if (raw) { // all elemenents (but not skip)
		if (skip && (elem == skip_lit))
		    skipped = true;  // found skip_lit and skipped it
		else
		    element[size++] = elem;
	    }
	    else {  // filter constant values
		if (vp->var_lev[INDEX(lit[i])].level > 0) {
		    if (skip && (elem == skip_lit))
			skipped = true;  // found skip_lit and skipped it
		    else
			element[size++] = elem;
		}
		else {
		    switch(get_value(vp,lit[i])) {
		    case I_TRUE:
			STK_LEAVE(element);
		    case I_FALSE:  // skip FALSE constants
			break;
		    case I_UNDEF:
		    case I_BOUND:
		    default:
			if (skip && (elem == skip_lit))
			    skipped = true;
			else
			    element[size++] = elem;
			break;
		    }
		}
	    }
	}
	if (raw || (size > 0)) {
	    if (as_tuple)
		r = enif_make_tuple_from_array(env, element, size);
	    else
		r = enif_make_list_from_array(env, element, size);
	}
	else { // size=0 && raw == false
	    if (skipped) {
		if (as_tuple)
		    r = enif_make_tuple(env, 0);
		else
		    r = enif_make_list(env, 0);
	    }
	    else
		r = enif_make_boolean(env, false);  // contradictory
	}
    } STK_END(element);
    return r;
}

// sort descending variable level
static int cmp_lev QSORT_ARGS(const void* ap,const void* bp,void* arg)
{
    varp_t* vp = (varp_t*) arg;
    lit_t a = *((lit_t*) ap);
    lit_t b = *((lit_t*) bp);
    if (a == b) return 0;
    return vp->var_lev[INDEX(b)].level - vp->var_lev[INDEX(a)].level;
}

// return {ClauseLength,Depth1,Depth2,Level2,Level3,ClauseIndex}
// Depth1 = Level1 - Level2
// Depth2 = Level2 - Level3
static ERL_NIF_TERM make_jump_info(ErlNifEnv* env, varp_t* vp, clause_t* cp)
{
    int j1,j2,j3;

    if (cp->size == 1)
	return enif_make_badarg(env);
    dynvar_resize(vp->tlit, cp->size);
    memcpy(vp->tlit, cp->lit, cp->size*sizeof(lit_t));
    // since we only need the 3 top element we could do
    // 3 bubble sorts with special case on len = 2,3
    QSORT(vp->tlit, cp->size, sizeof(lit_t), cmp_lev, vp);

    j1 = vp->var_lev[INDEX(vp->tlit[0])].level;
    j2 = vp->var_lev[INDEX(vp->tlit[1])].level;
    j3 = (cp->size == 2) ? 0 : vp->var_lev[INDEX(vp->tlit[2])].level;
    return enif_make_tuple6(env,
			    enif_make_long(env, cp->size),
			    enif_make_int(env, j1-j2),
			    enif_make_int(env, j2-j3),
			    enif_make_int(env, j2),
			    enif_make_int(env, j3),
			    make_cix(env, cp->cix));
}

// get status/length
static ERL_NIF_TERM varp_clause_info(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    nif_ctx_t* ctx = (nif_ctx_t*) enif_priv_data(env);    
    UNUSED(argc);
    clause_t* cp;
    varp_t* vp;
    cix_t cix;
    int clinfo;
    ERL_NIF_TERM key;    

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_cix(env, vp, argv[1], &cix))
	return enif_make_badarg(env);
    if ((cp = get_clause(vp, cix)) == NULL)
	return enif_make_badarg(env);

    if (!get_key(env, argv[2], &key))
	return enif_raise_exception(env, ATOM(arg2));

    if ((clinfo = lookup_atom(ctx->clinfo_hash, CLINFO_HASH_SIZE, key)) < 0) {
	return enif_raise_exception(env, ATOM(arg2));
    }
    
    switch(clinfo) {
    case CLINFO_LENGTH:
	return enif_make_long(env, cp->size);
    case CLINFO_JUMP:
	return make_jump_info(env, vp, cp);
    case CLINFO_STATUS: {
	if (cp->dead)
	    return ATOM(dead);
	else if (cp->conflict)
	    return ATOM(conflict);
	else
	    return enif_make_ok(env);
    }
    case CLINFO_WATCH: {
	if (cp->watched)
	    return enif_make_tuple2(env,
				    enif_make_int(env, export_l(cp->lit[0])),
				    enif_make_int(env, export_l(cp->lit[1])));
	return enif_make_boolean(env, 0);
    }
    case CLINFO_SET: {
	switch(GET_SI(cix)) {
	case ALPHA: return ATOM(alpha);
	case BETA: return ATOM(beta);
	case GAMMA: return ATOM(gamma);
	case DELTA: return ATOM(delta);
	default: return ATOM(undefined);
	}
    }
    default:
	return enif_make_badarg(env);
    }
}

static ERL_NIF_TERM varp_use_clause(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    clause_t* cp;
    varp_t* vp;
    cix_t cix;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_cix(env, vp, argv[1], &cix))
	return enif_make_badarg(env);
    if ((cp = get_clause(vp, cix)) == NULL)
	return enif_make_badarg(env);
    cp->stamp = vp->counter[BCP_COUNTER];
    return enif_make_ok(env);
}

static ERL_NIF_TERM varp_bump(ErlNifEnv* env, int argc,
			      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    variable_t* var;
    int bump;
    
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);    
    if (!vif_get_variable(env, vp, argv[1], &var))
	return enif_raise_exception(env, ATOM(variable));
    if (!get_bump(env, vp, argv[2], &bump))
	return enif_make_badarg(env);    
    variable_bump(vp, var, bump);
    return enif_make_ok(env);
}

static int vif_get_sub_flag(ErlNifEnv* env, ERL_NIF_TERM term, uint32_t* flag)
{
    nif_ctx_t* ctx = (nif_ctx_t*) enif_priv_data(env);    
    int sub;
    ERL_NIF_TERM key;

    if (!get_key(env, term, &key))
	return 0;
    if ((sub = lookup_atom(ctx->sub_hash, SUB_HASH_SIZE, key)) < 0)
	return 0;
    switch(sub) {
    case SUB_VARIABLE:*flag = SUB_FLAG_VAR; break;
    case SUB_ATOM: *flag = SUB_FLAG_ATOM; break;
    case SUB_NUMBER_OF_VARIABLES: *flag = SUB_FLAG_NUM_VARS; break;
    case SUB_NUMBER_OF_BOUND_VARIABLES: *flag = SUB_FLAG_NUM_BOUND; break;
    case SUB_NUMBER_OF_SUBST_VARIABLES:	*flag = SUB_FLAG_NUM_SUBST; break;
    case SUB_NUMBER_OF_CLAUSES: 	*flag = SUB_FLAG_NUM_CLAUSES; break;
    case SUB_NUMBER_OF_DEAD_CLAUSES:	*flag = SUB_FLAG_NUM_DEAD; break;
    case SUB_MAX_LEVEL:                 *flag = SUB_FLAG_MAX_LEVEL; break;
    case SUB_MAX_BOUND:                 *flag = SUB_FLAG_MAX_BOUND; break;
    case SUB_MIN_LEVEL:                 *flag = SUB_FLAG_MIN_LEVEL; break;
    case SUB_NUMBER_OF_CONFLICTS:	*flag = SUB_FLAG_NUM_CONFL; break;
    case SUB_NUMBER_OF_PROPAGATIONS:	*flag = SUB_FLAG_NUM_PROP; break;
    case SUB_NUMBER_OF_DECISIONS:	*flag = SUB_FLAG_NUM_DECI; break;
    case SUB_NUMBER_OF_BCPS:            *flag = SUB_FLAG_NUM_BCP; break;
    default: return 0;
    }
    return 1;
}

static int vif_get_sub_flags(ErlNifEnv* env, ERL_NIF_TERM term, uint32_t* flags)
{
    ERL_NIF_TERM list = term;
    uint32_t fs = 0;

    if (enif_is_atom(env, term)) {
	if (!vif_get_sub_flag(env, term, &fs))
	    return 0;
    }
    else {
	ERL_NIF_TERM head, tail;

	while(enif_get_list_cell(env, list, &head, &tail)) {
	    uint32_t f;
	    if (!vif_get_sub_flag(env, head, &f))
		return 0;
	    fs |= f;
	    list = tail;
	}
	if (!enif_is_empty_list(env, list))
	    return 0;
    }
    *flags = fs;
    return 1;
}

//
// FIXME: set flag(s) that indicate what kind of messages
// that are of interest.
//    assignment
//    substitution
//    statistics
//
static ERL_NIF_TERM varp_subscribe(ErlNifEnv* env, int argc,
				   const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    uint32_t flags;
    subscription_t* sp;
    int r;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);

    if (!vif_get_sub_flags(env, argv[1], &flags))
	return enif_make_badarg(env);

    if ((sp = obj_alloc(&vp->sub_allocator)) == NULL)
	return enif_make_badarg(env);
    r = enif_monitor_process(env, vp, enif_self(env,&sp->pid), &sp->mon);
    if (r != 0) {
	// r < 0 no down callback, r > 0 process not alive
	obj_free(&vp->sub_allocator, sp);
	return enif_make_badarg(env);
    }
    sp->flags = flags;
    dlist_insert_first(&vp->subs, sp);
    return enif_make_ok(env);
}

//
// unsubscribe(vp) -> ok: every subscription of the instance is gone,
// nothing more is reported (a backjump that has blocked a model binds
// under that block, which is nothing to tell the other instances)
//
static ERL_NIF_TERM varp_unsubscribe(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    subscription_t* sp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    while ((sp = dlist_first(&vp->subs)) != NULL) {
	enif_demonitor_process(env, vp, &sp->mon);
	dlist_remove(&vp->subs, sp);
	obj_free(&vp->sub_allocator, sp);
    }
    return enif_make_ok(env);
}

static ERL_NIF_TERM varp_get_clauses(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    ERL_NIF_TERM how = ATOM(literal);
    ERL_NIF_TERM list;
    lit_t xl;
    literal_t* lp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_l(env, vp, argv[1], &xl))
	return enif_make_badarg(env);

    lp = l2ll(vp, xl);
    list = enif_make_list(env, 0);

    if (argc == 3)
	how = argv[2];
    
    if (how == ATOM(watch)) {
	uint32_t i;
	for (i = 0; i < lp->nws; i++) {
	    ERL_NIF_TERM elem = make_cix(env, lp->ws[i].cp->cix);
	    list = enif_make_list_cell(env, elem, list);
	}
    }
    else if (how == ATOM(literal)) {
	cix_t* xptr = dynarray_element(lp->xref, 0);
	size_t  xlen = dynarray_size(lp->xref);
	while(xlen--) {
	    if (get_clause(vp, *xptr) != NULL) {
		ERL_NIF_TERM elem = make_cix(env, *xptr);
		list = enif_make_list_cell(env, elem, list);
	    }
	    xptr++;
	}
    }
    else if (how == ATOM(variable)) {
	variable_t* var = var_l(vp, xl);
	int i;

	for (i = 0; i < 2; i++) {
	    cix_t* xptr = dynarray_element(var->lit[i].xref, 0);
	    cix_t  xlen = dynarray_size(var->lit[i].xref);
	    while(xlen--) {
		if (get_clause(vp, *xptr) != NULL) {
		    ERL_NIF_TERM elem = make_cix(env, *xptr);
		    list = enif_make_list_cell(env, elem, list);
		}
		xptr++;
	    }
	}
    }
    else
	return enif_make_badarg(env);
    return list;
}

// Get first literal in queue
static ERL_NIF_TERM varp_queue_first(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (vp->opt.qtype == q_fifo) {
	if (vp->qhead < trail_top(vp))
	    return make_lit(env, neg_l(vp->bnd_map[vp->qhead]));
    }
    else if (vp->qn > 0)
	return make_lit(env, vp->qs[vp->qn-1]);
    return enif_make_boolean(env, false);
}

// Get next literal in queue (debug)
static ERL_NIF_TERM varp_queue_next(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    size_t size;
    lit_t xl;
    int i;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!vif_get_lit(env, vp, argv[1], &xl))
	return enif_make_badarg(env);
    if ((i = lqueue_member(vp, xl)) >= 0) {
	if (vp->opt.qtype == q_fifo) {
	    size = trail_top(vp);
	    if (i+1 < (int)size) return make_lit(env, neg_l(vp->bnd_map[i+1]));
	}
	else if (i-1 >= 0)   // the stack pops from the top
	    return make_lit(env, vp->qs[i-1]);
    }
    return enif_make_boolean(env, false);
}

// Clear the literal queue
static ERL_NIF_TERM varp_queue_clear(ErlNifEnv* env, int argc,
				     const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    lqueue_clear(vp);
    return enif_make_boolean(env, true);
}

// get_descision(Vp, Level)
// return decision "literal" on Level

static ERL_NIF_TERM varp_get_decision(ErlNifEnv* env, int argc,
				      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int level;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!enif_get_int(env, argv[1], &level) || (level<0) || (level > vp->level))
	return enif_make_badarg(env);
    if (vp->bnd[level].decision == LIT_FALSE)
	return enif_make_boolean(env, false);
    else
	return enif_make_int(env, export_l(vp->bnd[level].decision));
}

// get_undo_state(Vp, Level)
// return undo state on Level

static ERL_NIF_TERM varp_get_undo_state(ErlNifEnv* env, int argc,
					const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int level;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!enif_get_int(env, argv[1], &level) || (level<0) || (level > vp->level))
	return enif_make_badarg(env);
    return enif_make_string(env, bnd_state_name[vp->bnd[level].t],
			    ERL_NIF_LATIN1);
}

//
// get_bindings(Vp, [Level,[Trail[, Tuple]]]) -> [binding()]
//
static ERL_NIF_TERM varp_get_bindings(ErlNifEnv* env, int argc,
				      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int level;
    int as_trail    = false;
    int as_tuple    = true;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    level = vp->level;
    if (argc >= 2) {
	if (!enif_get_int(env, argv[1], &level) || (level<0))
	    return enif_make_badarg(env);
	if (argc >= 3) {
	    if (!enif_get_boolean(env, argv[2], &as_trail))
		return enif_make_badarg(env);
	    if (argc >= 4) {
		if (!enif_get_boolean(env, argv[3], &as_tuple))
		    return enif_make_badarg(env);
	    }
	}
    }
    if (level <= vp->level) {
	int size   = vp->bnd[level].size;
	lit_t* bpv = bindings_at(vp, level);
	ERL_NIF_TERM r;
	STK_BEGIN(ERL_NIF_TERM,element,size) {
	    int i = as_trail ? 0 : size-1;
	    int s  = as_trail ? 1 : -1;
	    int j;
	    for (j = size-1; j >= 0; j--) {
		element[i] = make_lit(env,bpv[j]);
		i += s;
	    }
	    if (as_tuple)
		r = enif_make_tuple_from_array(env, element, size);
	    else
		r = enif_make_list_from_array(env, element, size);
	} STK_END0(element);
	return r;
    }
    if (as_tuple)
	return enif_make_tuple(env, 0);
    else
	return enif_make_list(env, 0);
}

//
// get_nbindings(Vp, Count, [Trail[, Tuple]]) ->
//    [binding()]
//
static ERL_NIF_TERM varp_get_nbindings(ErlNifEnv* env, int argc,
				       const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int count;
    int level;
    int as_trail    = false;
    int as_tuple    = true;    
    ERL_NIF_TERM r;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!enif_get_int(env, argv[1], &count) || (count < 0))
	return enif_make_badarg(env);
    if (argc >= 3) {
	if (!enif_get_boolean(env, argv[2], &as_trail))
	    return enif_make_badarg(env);
	if (argc >= 4) {
	    if (!enif_get_boolean(env, argv[3], &as_tuple))
		return enif_make_badarg(env);
	}
    }
    
    STK_BEGIN(ERL_NIF_TERM, elements, count) {
	int j = 0;
	if (as_trail) {  // first binding first
	    int remain = count;
	    level = 0;
	    while((level <= vp->level) && (remain > 0)) {
		lit_t* bpv = bindings_at(vp,level);
		int n = vp->bnd[level].size;
		int i = 0;
		while(remain-- && (i < n)) {
		    elements[j++] = make_lit(env,bpv[i++]);
		}
		level++;
	    }
	}
	else { // Last bindings first
	    int remain = count;
	    level = vp->level;
	    while((level >= 0) && (remain > 0)) {
		lit_t* bpv = bindings_at(vp, level);
		int n = vp->bnd[level].size;
		int i = n;
		while(remain-- && (i >= 0)) {
		    elements[j++] = make_lit(env,bpv[--i]);
		}
		level--;
	    }
	}
	if (as_tuple)
	    r = enif_make_tuple_from_array(env, elements, j);
	else
	    r = enif_make_list_from_array(env, elements, j);	
    } STK_END0(elements);
    return r;
}

// get_number_of_bindings(Vp, Level) -> unsigned()
// return number of bindings on Level

static ERL_NIF_TERM varp_get_number_of_bindings(ErlNifEnv* env, int argc,
						const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int level;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!enif_get_int(env, argv[1], &level) || (level < 0) ||
	(level >= (int)dynvar_size(vp->bnd)))
	return enif_make_badarg(env);
    return enif_make_uint(env, vp->bnd[level].size);
}

static ERL_NIF_TERM varp_unmark(ErlNifEnv* env, int argc,
				const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    unmark_all(vp);
    return enif_make_ok(env);
}

// Mark, with mark0 list of literals, tuple of literals or bindings
// on a level optionally concat, do not clear marks before assigning new
static ERL_NIF_TERM varp_mark(ErlNifEnv* env, int argc,
			      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int arity;
    int level;
    int unmark = true;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (argc >= 3) {
	if (!enif_get_boolean(env, argv[2], &unmark))
	    return enif_make_badarg(env);
    }

    if (unmark)
	unmark_all(vp);

    if (enif_get_int(env, argv[1], &level)) {
	if ((level < 1) || (level >= (int)dynvar_size(vp->bnd)))
	    return enif_make_badarg(env);
	else {
	    size_t size = vp->bnd[level].size;
	    lit_t* bpv = bindings_at(vp, level);
	    int i;
	    for (i = 0; i < (int)size; i++) {
		lit_t xl = bpv[i];
		mark0_lit(vp, xl);
	    }
	}
    }
    else if (!vif_load_tlit(env, vp, &arity, argv[1]))
	return enif_make_badarg(env);
    else {
	int i;
	for (i = 0; i < arity; i++)
	    mark0_lit(vp, vp->tlit[i]);
    }
    return enif_make_ok(env);
}


// remove elements not marked with both mark0 and mark1 and
// remove mark1 in case an element as both mark0 and mark1
static void intersect_marked(varp_t* vp)
{
    size_t nmarked = dynvar_size(vp->mark_stack);
    int i = 0;

    while(i < (int)nmarked) {
	lit_t vl = vp->mark_stack[i];
	if (is_marked(vp, vl, VAR_MARK0|VAR_MARK1)) {
	    // both mark 0 and 1 - retain only mark 0
	    clr_marks(vp, vl, VAR_MARK1);
	    i++;
	}
	else {
	    // remove element i
	    clr_marks(vp, vl, VAR_MARKL|VAR_MARK0|VAR_MARK1|VAR_MARKN);
	    // shrink stack by swapping in last element
	    vp->mark_stack[i] = vp->mark_stack[nmarked-1];
	    nmarked--;
	}
    }
    dynvar_resize(vp->mark_stack, nmarked);
}

// Mark all literals that are marked as mark0 with mark1 (markn is checked)
// Then marked variables with both mark0 and mark1 are kept and
// marked as mark0 together with markn flags, other marks are removed
//
static ERL_NIF_TERM varp_intersect_marks(ErlNifEnv* env, int argc,
					 const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int arity;
    int level;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);

    if (enif_get_int(env, argv[1], &level)) {
	if ((level < 1) || (level >= (int)dynvar_size(vp->bnd)))
	    return enif_make_badarg(env);
	else {
	    size_t size = vp->bnd[level].size;
	    lit_t* bpv = bindings_at(vp, level);
	    int i;
	    for (i = 0; i < (int)size; i++) {
		lit_t xl = bpv[i];
		add_mark1_lit(vp, xl);
	    }	    
	}
    }
    else {
	int i;
	if (!vif_load_tlit(env, vp, &arity, argv[1]))
	    return enif_make_badarg(env);
	for (i = 0; i < arity; i++) {
	    add_mark1_lit(vp, vp->tlit[i]);
	}
    }
    intersect_marked(vp);
    return enif_make_ok(env);
}

// return a list/tuple of literals that are marked with mark0 (|markn)
static ERL_NIF_TERM varp_get_marked(ErlNifEnv* env, int argc,
				    const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    int tuple = false;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    if (!enif_get_boolean(env, argv[1], &tuple))
	return enif_make_badarg(env);
    {
	size_t size = dynvar_size(vp->mark_stack);
	ERL_NIF_TERM r;
	STK_BEGIN(ERL_NIF_TERM, elements, size) {
	    int i;
	    int j = 0;
	    for (i = 0; i < (int)size; i++) {
		lit_t vl = vp->mark_stack[i];
		if (is_marked(vp, vl, VAR_MARK0)) {
		    if (is_marked(vp, vl, VAR_MARKN))
			vl = L_NEG(vl);
		    elements[j++] = make_lit(env, vl);
		}
	    }
	    if (tuple)
		r = enif_make_tuple_from_array(env,elements,j);
	    else
		r = enif_make_list_from_array(env,elements,j);
	} STK_END0(elements);
	return r;
    }
}

static int mark_intersect_var(ErlNifEnv* env, varp_t* vp,
			      ERL_NIF_TERM var,
			      const ERL_NIF_TERM* elem0,
			      ERL_NIF_TERM* element,
			      size_t size0)
{
    int i;
    int j = 0;

    for (i = 0; i < (int)size0; i++) {
	ERL_NIF_TERM x = elem0[i];
	lit_t xl;
	lit_t vl;
	if (!vif_get_lit(env, vp, x, &xl))
	    return -1;
	vl = L_VAR(xl);
	if (is_marked(vp, vl, VAR_MARK0)) {
	    int neg = is_marked(vp, vl, VAR_MARKN);
	    if (neg == is_neg_l(xl))
		element[j++] = x;
	    else {
		ERL_NIF_TERM nx = make_lit(env, neg_l(xl));
		element[j++] = enif_make_tuple2(env, var, nx);
	    }
	}
    }
    return j;
}

static ERL_NIF_TERM varp_intersect_var(ErlNifEnv* env, int argc,
				       const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    const ERL_NIF_TERM* elem0;
    int arity;
    int level;
    unsigned len;
    ERL_NIF_TERM var;
    lit_t x;
    int as_tuple = false;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    var = argv[1];
    if (!vif_get_lit(env, vp, argv[1], &x))
	enif_raise_exception(env, ATOM(literal));
    if (!enif_get_boolean(env, argv[3], &as_tuple))
	return enif_make_badarg(env);

    if (enif_get_int(env, argv[2], &level)) {
	if ((level < 1) || (level >= (int)dynvar_size(vp->bnd)))
	    return enif_make_badarg(env);
	else {
	    size_t n = vp->bnd[level].size;
	    lit_t* bpv = bindings_at(vp, level);
	    int size = 0;
	    ERL_NIF_TERM r;

	    STK_BEGIN(ERL_NIF_TERM, element, n) {
		int j = n;
		int i;
		for (i = n-1; i >= 0; i--) {
		    lit_t xl = bpv[i];
		    lit_t vl = L_VAR(xl);
		    if (is_marked(vp, vl, VAR_MARK0)) {
			int neg = is_marked(vp, vl, VAR_MARKN);
			if (neg == is_neg_l(xl)) {
			    element[--j] = make_lit(env, xl);
			    size++;
			}
			else {
			    ERL_NIF_TERM nx = make_lit(env, neg_l(xl));
			    element[--j] = enif_make_tuple2(env, var, nx);
			    size++;
			}
		    }
		}
		if (as_tuple)
		    r = enif_make_tuple_from_array(env,&element[j],size);
		else
		    r = enif_make_list_from_array(env,&element[j],size);
	    } STK_END0(element);
	    return r;	    
	}
    }
    else if (enif_get_tuple(env, argv[2], &arity, &elem0)) { // as tuple
	int size;
	ERL_NIF_TERM r;
	STK_BEGIN(ERL_NIF_TERM, element, arity) {
	    if ((size=mark_intersect_var(env,vp,var,elem0,element,arity)) < 0) {
		r = enif_make_badarg(env);
		STK_LEAVE(element);
	    }
	    if (as_tuple)
		r = enif_make_tuple_from_array(env,element,size);
	    else
		r = enif_make_list_from_array(env, element, size);
	} STK_END(element);
	return r;
    }
    else if (enif_get_list_length(env, argv[2], &len)) { // as list
	ERL_NIF_TERM r;
	STK_BEGIN(ERL_NIF_TERM, elem, len) {
	    STK_BEGIN(ERL_NIF_TERM, element1, len) {
		ERL_NIF_TERM list;
		ERL_NIF_TERM head, tail;
		int i = 0;
		int size;

		list = argv[2];
		while(enif_get_list_cell(env, list, &head, &tail)) {
		    elem[i++] = head;
		    list = tail;
		}
		ASSERT(i == (int)len);
		if ((size=mark_intersect_var(env,vp,var,elem,element1,len))<0)
		    r = enif_make_badarg(env);
		else {
		    if (as_tuple)
			r = enif_make_tuple_from_array(env, element1, size);
		    else
			r = enif_make_list_from_array(env, element1, size);
		}
	    } STK_END0(element1);
	} STK_END0(elem);
	return r;
    }
    else
	return enif_make_badarg(env);
}

// return a 32 bit random number 
static ERL_NIF_TERM varp_rand(ErlNifEnv* env, int argc,
			      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;

    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);    
    return enif_make_uint64(env, arc4_random(&vp->as));
}


// lookup varp only
static ERL_NIF_TERM varp_noop(ErlNifEnv* env, int argc,
			      const ERL_NIF_TERM argv[])
{
    UNUSED(argc);
    varp_t* vp;
    if (!enif_get_resource(env, argv[0], varp_res, (void**) &vp))
	return enif_make_badarg(env);
    return enif_make_ok(env);
}

// create all tracing NIFs
#ifdef NIF_TRACE

static void trace_print_arg_list(ErlNifEnv* env,int argc,const ERL_NIF_TERM argv[])
{
    enif_fprintf(stdout, "(");
    if (argc > 0) {
	int i;
	if (enif_is_ref(env, argv[0]))
	    enif_fprintf(stdout, "$VP");
	else
	    enif_print(stdout, argv[0]);
	for (i = 1; i < argc; i++) {
	    enif_fprintf(stdout, ",");
	    enif_print(stdout, argv[i]);
	}
    }
    enif_fprintf(stdout, ")");
}

#define NIF(name, arity, func) \
static ERL_NIF_TERM trace##_##func##_##arity(ErlNifEnv* env, int argc,const ERL_NIF_TERM argv[]) \
{ \
    ERL_NIF_TERM result;					\
    enif_fprintf(stdout, "ENTER %s", (name));			\
    trace_print_arg_list(env, argc, argv);			\
    enif_fprintf(stdout, "\r\n");				\
    result = func(env, argc, argv);				\
    enif_fprintf(stdout, "  RESULT=%T\r\n", (result));		\
    enif_fprintf(stdout, "LEAVE %s\r\n", (name));		\
    return result;						\
}

NIF_LIST
#undef NIF

#endif


static int load_atoms(ErlNifEnv* env)
{
    LOAD_ATOM(user);
    LOAD_ATOM(system);    
    LOAD_ATOM(arg0);
    LOAD_ATOM(arg1);
    LOAD_ATOM(arg2);
    LOAD_ATOM(arg3);
    LOAD_ATOM(arg4);
    LOAD_ATOM(system_limit);
    LOAD_ATOM(memory_limit);    
    LOAD_ATOM(internal1);
    LOAD_ATOM(internal2);    
    LOAD_ATOM(alpha);
    LOAD_ATOM(beta);
    LOAD_ATOM(atom);
    LOAD_ATOM(bcp_counter);
    LOAD_ATOM(clause_2_counter);
    LOAD_ATOM(clause_3_counter);
    LOAD_ATOM(clause_d_counter);
    LOAD_ATOM(clause_n_counter);
    LOAD_ATOM(clause_m_counter);
    LOAD_ATOM(conflict_counter);
    LOAD_ATOM(propagation_counter);
    LOAD_ATOM(decision_counter);
    LOAD_ATOM(mark_counter);    
    LOAD_ATOM(conflict);
    LOAD_ATOM(dead);
    LOAD_ATOM(default);
    LOAD_ATOM(delta);
    LOAD_ATOM(done);
    LOAD_ATOM(error);
    LOAD_ATOM(false);
    LOAD_ATOM(fifo);
    LOAD_ATOM(flags);
    LOAD_ATOM(gamma);
    LOAD_ATOM(hash);
    LOAD_ATOM(ignore);
    LOAD_ATOM(implication);
    LOAD_ATOM(implication_clause);
    LOAD_ATOM(inqueue);
    LOAD_ATOM(is_atom);
    LOAD_ATOM(is_used);
    LOAD_ATOM(jump);
    LOAD_ATOM(length);
    LOAD_ATOM(level);
    LOAD_ATOM(lifo);
    LOAD_ATOM(literal);
    LOAD_ATOM(literal_integer);
    LOAD_ATOM(literal_size);
    LOAD_ATOM(local);
    LOAD_ATOM(global);
    LOAD_ATOM(mark);
    LOAD_ATOM(max_bound);
    LOAD_ATOM(max_conflicting);
    LOAD_ATOM(max_level);
    LOAD_ATOM(min_level);
    LOAD_ATOM(number_of_bound_variables);
    LOAD_ATOM(number_of_clauses);
    LOAD_ATOM(number_of_conflicting_clauses);
    LOAD_ATOM(number_of_dead_clauses);
    LOAD_ATOM(number_of_learnt_clauses);
    LOAD_ATOM(learnt_counter);
    LOAD_ATOM(learnt_literal_counter);
    LOAD_ATOM(number_of_fixed_variables);
    LOAD_ATOM(number_of_subst_variables);
    LOAD_ATOM(number_of_unbound_variables);
    LOAD_ATOM(number_of_variables);
    LOAD_ATOM(number_of_conflicts);
    LOAD_ATOM(number_of_propagations);
    LOAD_ATOM(number_of_decisions);
    LOAD_ATOM(number_of_bcps);
    LOAD_ATOM(off);
    LOAD_ATOM(phase);
    LOAD_ATOM(init_phase);
    LOAD_ATOM(qtype);
    LOAD_ATOM(queue);
    LOAD_ATOM(recursive);
    LOAD_ATOM(reset);
    LOAD_ATOM(set);
    LOAD_ATOM(size);
    LOAD_ATOM(status);
    LOAD_ATOM(symbol);
    LOAD_ATOM(toggle);
    LOAD_ATOM(true);
    LOAD_ATOM(turbo);
    LOAD_ATOM(undefined);
    LOAD_ATOM(unit);
    LOAD_ATOM(use);
    LOAD_ATOM(use_phase);
    LOAD_ATOM(all_used);
    LOAD_ATOM(value_packing);
    LOAD_ATOM(variable);
    LOAD_ATOM(varp);
    LOAD_ATOM(watch);
    LOAD_ATOM(xref);
    LOAD_ATOM(vsids);
    LOAD_ATOM(decay);
    LOAD_ATOM(none);
    LOAD_ATOM(log2);
    LOAD_ATOM(log10);
    // LOAD_ATOM(rank);
    LOAD_ATOM(next);
    LOAD_ATOM(version);
    LOAD_ATOM(seed);
    LOAD_ATOM(carry);
    LOAD_ATOM(borrow);
    LOAD_ATOM(overflow);
    LOAD_ATOM(divz);
    LOAD_ATOM(icase);
    LOAD_ATOM_STRING(exclamation_mark, "!");
    LOAD_ATOM(identity);
    LOAD_ATOM_STRING(p_identity, "+identity");
    LOAD_ATOM_STRING(n_identity, "-identity");
    LOAD_ATOM_STRING(e_identity, "=identity");
    LOAD_ATOM(random);
    LOAD_ATOM_STRING(p_random, "+random");
    LOAD_ATOM_STRING(n_random, "-random");
    LOAD_ATOM_STRING(e_random, "=random");
    LOAD_ATOM(degree);
    LOAD_ATOM_STRING(p_degree, "+degree");
    LOAD_ATOM_STRING(n_degree, "-degree");
    LOAD_ATOM_STRING(e_degree, "=degree");
    LOAD_ATOM(rank);
    LOAD_ATOM_STRING(p_rank, "+rank");
    LOAD_ATOM_STRING(n_rank, "-rank");
    LOAD_ATOM_STRING(e_rank, "=rank");

    LOAD_ATOM(memory_literal_size);
    LOAD_ATOM(memory_clause_size);
    LOAD_ATOM(memory_variable_size);
    LOAD_ATOM(memory_symbol_size);
    LOAD_ATOM(memory_size);
    return 0;
}

static void varp_down(ErlNifEnv* env, void* obj,
		      ErlNifPid* pid, ErlNifMonitor* mon)
{
    UNUSED(env);
    UNUSED(pid);
    varp_t* vp = (varp_t*) obj;
    subscription_t* sp = dlist_first(&vp->subs);

    DBG("varp_down called\r\n");

    while(sp != NULL) {
	if (enif_compare_monitors(mon, &sp->mon) == 0) {
#ifdef DEBUG
	    char buf[80];
	    enif_snprintf(buf, sizeof(buf), "process %T died",
			  enif_make_pid(env, &sp->pid));
	    enif_fprintf(stdout, "%s\r\n", buf);
#endif
	    dlist_remove(&vp->subs, sp);
	    obj_free(&vp->sub_allocator, sp);
	    return;
	}
	sp = dlist_next(sp);
    }
}

static void varp_dtor(ErlNifEnv* env, void* obj)
{
    UNUSED(env);
    varp_t* vp = (varp_t*) obj;

    DBG("dtor\r\n");
    cleanup(vp);
}

static void varp_stop(ErlNifEnv* env, void* obj,
		      ErlNifEvent event, int is_direct_call)
{
    UNUSED(env);
    varp_t* vp = (varp_t*) obj;
    UNUSED(vp);
    UNUSED(event);
    UNUSED(is_direct_call);
    DBG("varp_stop called\r\n");
    // clean up an event (close it)
}

static int varp_load(ErlNifEnv* env, void** priv_data, ERL_NIF_TERM load_info)
{
    ErlNifResourceFlags tried;
    UNUSED(env);
    UNUSED(load_info);
    ErlNifResourceTypeInit rinit;
    nif_ctx_t* ctx;    

    DBG("varp_load called\r\n");

    xnif_init(env);

    rinit.dtor = varp_dtor;
    rinit.stop = varp_stop;
    rinit.down = varp_down;

    if ((ctx = (nif_ctx_t*) enif_alloc(sizeof(nif_ctx_t))) == NULL)
	return -1;    

    // Create resource types
    varp_res = enif_open_resource_type_x(env, "varp", &rinit,
					 ERL_NIF_RT_CREATE,
					 &tried);
    if (load_atoms(env) < 0)
	return -1;
    hash_helems("opt",ctx->opt_hash,OPT_HASH_SIZE,opt_elems);
    hash_helems("stat",ctx->stat_hash,STAT_HASH_SIZE,stat_elems);
    hash_helems("varinfo",ctx->varinfo_hash,VARINFO_HASH_SIZE,varinfo_elems);
    hash_helems("litinfo",ctx->litinfo_hash,LITINFO_HASH_SIZE,litinfo_elems);
    hash_helems("clinfo",ctx->clinfo_hash,CLINFO_HASH_SIZE,clinfo_elems);
    hash_helems("sub",ctx->sub_hash,SUB_HASH_SIZE,sub_elems);
    hash_helems("ord",ctx->ord_hash,ORD_HASH_SIZE,ord_elems);
    *priv_data = ctx;
    return 0;
}

static int varp_upgrade(ErlNifEnv* env, void** priv_data, void** old_priv_data,
			ERL_NIF_TERM load_info)
{
    ErlNifResourceFlags tried;
    UNUSED(load_info);
    ErlNifResourceTypeInit rinit;
    nif_ctx_t* ctx = (nif_ctx_t*) *old_priv_data;
    
    DBG("varp_upgrade called\r\n");

    rinit.dtor = varp_dtor;
    rinit.stop = varp_stop;
    rinit.down = varp_down;

    varp_res = enif_open_resource_type_x(env, "varp", &rinit,
					 ERL_NIF_RT_CREATE |
					 ERL_NIF_RT_TAKEOVER,
					 &tried);

    if (load_atoms(env) < 0)
	return -1;
    hash_helems("opt",ctx->opt_hash,OPT_HASH_SIZE,opt_elems);
    hash_helems("stat",ctx->stat_hash,STAT_HASH_SIZE,stat_elems);
    hash_helems("varinfo",ctx->varinfo_hash,VARINFO_HASH_SIZE,varinfo_elems);
    hash_helems("litinfo",ctx->litinfo_hash,LITINFO_HASH_SIZE,litinfo_elems);
    hash_helems("clinfo",ctx->clinfo_hash,CLINFO_HASH_SIZE,clinfo_elems);
    hash_helems("sub",ctx->sub_hash,SUB_HASH_SIZE,sub_elems);
    hash_helems("ord",ctx->ord_hash,ORD_HASH_SIZE,ord_elems);    
    *priv_data = *old_priv_data;
    return 0;
}

static void varp_unload(ErlNifEnv* env, void* priv_data)
{
    UNUSED(env);
    nif_ctx_t* ctx = (nif_ctx_t*) priv_data;    

    DBG("varp_unload called\r\n");
    enif_free(ctx);    
}

ERL_NIF_INIT(varp_nif, varp_funcs,
	     varp_load, NULL,
	     varp_upgrade, varp_unload)
