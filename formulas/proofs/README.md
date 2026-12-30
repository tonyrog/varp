# Proof logs

A search that answers `% 0` has refuted the formula. The proof log is
the evidence: what the search learnt, in the order it learnt it, so
that a program other than the solver can check that the formula
really is unsatisfiable. Each directory here holds one formula, the
flags that make varp write a log in one format, a `README.md` saying
why that format is the one the case needs, and a `check.sh` that
writes the log and verifies it. `make check` runs them all; the
outputs land in each directory's `out/`.

| directory | formula | flags | log | checked by |
|---|---|---|---|---|
| [drup](drup/) | pigeonhole, clauses | `--proof-output text` or `binary` | DRUP: learnt clauses and deletions | `varp validate` |
| [lrat](lrat/) | pigeonhole, clauses | `--lrat <base>` | `.cnf` + `.lrat` with hints | varp, `tools/check_lrat.py`, `lrat-check`, `cake_lpr` |
| [veripb](veripb/) | pigeonhole as cardinality rules, `--ops pb` | `--veripb <base>` | `.opb` + `.pbp` (VeriPB 2.0) | `tools/check_pbp.py`, `veripb` |
| [veripb_mix](veripb_mix/) | clauses and rules in one formula | `--ops pb --veripb` | `.opb` + `.pbp` | `tools/check_pbp.py`, `veripb` |
| [veripb_weighted](veripb_weighted/) | factoring, weighted equalities | `--ops pb --veripb` | `.opb` + `.pbp` | known gap: not rup-checkable |
| [interpolate](interpolate/) | transition systems, `bmc --interpolate` | `--invariant <file>` | a varp formula: the inductive invariant | `varp sat bj` on the certificate |

## Why more than one format

**DRUP** is what the search writes with the least effort: every learnt
clause as it is installed, every deletion, the empty clause last. It
says *what* was derived, not *from what*. The checker has to find the
derivation itself: for each clause, assume its negation, propagate,
and expect a conflict (reverse unit propagation, RUP). That is cheap
for the solver and expensive for the checker, and it needs the
checker to have the formula in the same variables. varp's text log
names literals by their symbols, `!P(1,4)`, so only varp can read it
back against a `.varp` file; `varp validate` rebuilds the formula
and replays the log on it, the replay of `--proof-output memory`.
Text is for reading, binary is the same log compressed.

**LRAT** adds hints: with every learnt clause, the ids of the clauses
it follows from, in an order where each hint is unit under the
negation of the new clause and the earlier hints, the last one
falsified. A checker then needs nothing but unit propagation along
the hints, no search, no watched literals, and it can be small enough
to verify formally (`cake_lpr` is). varp gets the hints from the
replay: the implication graph of the conflict names the antecedents.
The `.cnf` is the formula as the replay saw it, folded at level 0,
in varp's own variable numbers. The format states clauses only.

**VeriPB** is the format for pseudo-Boolean reasoning: constraints
`sum a_i l_i >= d`, and proof steps that are either `rup` (checked by
pseudo-Boolean unit propagation: a constraint with slack s forces
every literal whose coefficient exceeds s) or `pol`, an explicit
cutting-planes derivation (add, multiply, divide, saturate). Under
`--ops pb` a `[EQ k]` or a linear comparison is a rule in the solver,
not a set of clauses, and only VeriPB can state it; `--lrat` refuses
such a formula. varp writes the clauses and the rules as the `.opb`
and every learnt clause as a `rup` step.

**The gap.** A `rup` step is only as strong as unit propagation over
the constraints as written. varp's equality rule propagates with a
column propagator that reasons about the bits of a weighted sum, and
that is stronger: a learnt clause that rests on such a propagation
is sound but not `rup`. `veripb_weighted` shows it on factoring, where
the first steps check and then one does not. Those steps need `pol`
derivations, the cutting-planes counterpart of the column argument
(division by a power of two is how cutting planes states parity).
Writing them is the next step for the PB side; until then the VeriPB
output is complete for clauses and cardinality rules and partial for
weighted equalities.

**Interpolation** proves a property of a transition system, and the
proof of that is not a resolution proof but an inductive invariant:
a set of states R that contains the initial states, is closed under
the transition relation, and excludes every violation. `bmc
--interpolate --invariant <file>` writes R as a varp formula over the
system, with the three conditions as a disjunction, so that `varp
sat bj <file>` answering `% 0` is the check. Nothing of the
interpolation is involved in that check; the shared nodes of the
interpolants are declared variables defined by equivalences
(Tseitin), so the file stays the size of the proof.

## The tools

`tools/check_lrat.py` and `tools/check_pbp.py` are small checkers
written without varp, for the cases where the standard checkers are
not installed. They are not formally verified; they are independent.
`tools/varp.sh` runs varp from the build tree when `varp` is not on
the PATH. The standard checkers are picked up when present:
`lrat-check` (from drat-trim) and `cake_lpr` for LRAT, `veripb` for the
PB proofs:

    git clone https://github.com/marijnheule/drat-trim && make -C drat-trim   # drat-trim, lrat-check
    git clone https://github.com/tanyongkiam/cake_lpr && make -C cake_lpr     # cake_lpr, a verified checker
    cargo install veripb      # VeriPB 3, Rust; or cargo install --path . in a clone of
                              # https://gitlab.com/MIAOresearch/software/VeriPB
