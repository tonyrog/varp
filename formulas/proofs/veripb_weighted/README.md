# VeriPB with weighted equalities: the known gap

    varp --ops pb --veripb factor --outdir out sat bj n=509 factor.varp
    python3 tools/check_pbp.py out/factor.opb out/factor.pbp

Factoring 509, a prime, so the formula is unsatisfiable. Under `--ops
pb` the comparisons and the equalities over the bit vectors are rules
with weights `1, 2, 4, ...`, and the equality rule propagates with a
column propagator: it reasons about the bits of the weighted sum,
carries and all, and derives facts that pseudo-Boolean unit
propagation over the same constraint does not reach (a parity, for
one: the lowest column of an even sum is even). A learnt clause that
rests on such a propagation is sound, but it is not a `rup` step.
The check stops at the first one:

    pbp: FAILED at line 18: not implied by unit propagation: +1 ~x1 >= 1

The literal is implied by the formula (adding `+1 x1 >= 1` to the
`.opb` makes it unsatisfiable to varp), just not by propagation.

## Why the format needs more here

VeriPB has the steps for it: `pol` writes an explicit cutting-planes
derivation, and division by a power of two with rounding is how
cutting planes states what a column argument states. Writing the
column propagator's explanations as `pol` steps is the piece that is
missing; with it, the proofs of `--ops pb` are complete. The same
goes for `--eliminate`, whose rows are integer combinations of the
original equations, each a `pol` line. Until then this directory
records the gap: `check.sh` expects the failure and says so, and will
say when it no longer fails.
