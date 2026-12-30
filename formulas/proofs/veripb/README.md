# VeriPB: rules, not clauses

    varp --ops pb --veripb pigeon_rules --outdir out sat bj pigeon_rules.varp
    python3 tools/check_pbp.py out/pigeon_rules.opb out/pigeon_rules.pbp

The pigeonhole formula written with cardinality quantifiers, `[EQ 1]`
for "each pigeon in exactly one hole" and `[LTE 1]` for "at most one
pigeon a hole". Under `--ops pb` these are rules in the solver, one
constraint each, not the clauses a circuit encoding would make. The
learnt clauses are clauses as before, but what they follow from is a
rule, and no clause format can say so.

`--veripb <base>` writes the formula as `pigeon_rules.opb`, the
clauses as `>= 1` constraints and the rules after them, an equality
as two inequalities, and the proof as `pigeon_rules.pbp` in VeriPB's
format version 2.0: `f 20` loads the constraints, each learnt clause
is a `rup` step, deletions are `del id`, the empty clause is `rup >=
1 ;` and the proof concludes `UNSAT`.

## Why this format

A `rup` step is checked by pseudo-Boolean unit propagation: a
constraint `sum a_i l_i >= d` with slack `s` (the coefficients of the
literals not yet false, minus `d`) is in conflict when `s < 0` and
forces every unassigned literal with `a_i > s`. For cardinality
constraints this is exactly as strong as the rule's own propagation,
so every step varp learns is a `rup` step and the proof is complete.
`tools/check_pbp.py` implements that propagation and nothing else;
`veripb` is the reference checker.

## check.sh

Writes the proof, sees `--lrat` refuse the same formula, checks with
`check_pbp.py` and with `veripb` when installed, and strengthens one
step to see it refused.
