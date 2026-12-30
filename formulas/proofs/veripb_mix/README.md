# VeriPB: clauses and rules together

    varp --ops pb --veripb pigeon_mixed --outdir out sat bj pigeon_mixed.varp
    python3 tools/check_pbp.py out/pigeon_mixed.opb out/pigeon_mixed.pbp

The same pigeonhole, half and half: "each pigeon in exactly one hole"
as `[EQ 1]` rules, "no two pigeons in a hole" as the binary clauses
`not (P(p,j) and P(q,j))`. A learnt clause in this proof may rest on
clauses, on a rule, or on both, and the `.opb` carries both kinds
with one numbering: the clauses first, then the two halves of each
equality.

## Why this format

This is the common case for varp under `--ops pb`: a formula is
gates for the most part, with the counting parts as rules, and the
proof must speak of both in one file. VeriPB does; LRAT cannot name
a rule and `varp validate` can only replay against varp's own rules.
With cardinality rules every step is `rup`, as in `veripb/`; the
formula shows that the mixture itself costs nothing.

## check.sh

Writes the proof, counts the two kinds of constraints, checks with
`check_pbp.py` and with `veripb` when installed.
