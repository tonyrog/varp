# DRUP: the log the search writes

    varp --proof-output text --outdir out --proof-file pigeon.drup sat bj n=6 pigeon.varp
    varp validate -t text -f out/pigeon.drup n=6 pigeon.varp

The pigeonhole formula with 6 pigeons and 5 holes has no model, and bj
says so after 153 learnt clauses. `--proof-output text` writes each of
them as it is installed, one a line, literals as symbols, `0` last;
`d` before a clause is a deletion, and the last line is the empty
clause, `0` alone:

    !P(1,4) P(2,3) P(2,2) P(2,1) P(6,1) P(6,2) P(6,3) 0

This is DRUP (deletion, reverse unit propagation): the log says what
was learnt, not how. A checker must show each clause follows from the
formula and the clauses before it by unit propagation alone, which is
what a CDCL solver guarantees of what it learns. `--proof-output
binary` is the same log with the literals compressed, for size.

## Why this format

It is the cheapest log for the solver, a write per learnt clause, and
it is what every CDCL solver can emit. Its cost is on the checker,
which repeats the propagation the solver did. The literals here are
varp's symbols, so the checker must build the same formula: `varp
validate` does, from the same file and options, then replays the log
on it with `varp_proof`, the replay behind `--proof-output memory`.
A log replayed against a different formula (`n=7` below) is refused.
For a formula that is DIMACS to begin with, the text log is plain
numbers and `drat-trim` reads it; a `.varp` formula with symbols is
checked by varp only, and that is why LRAT is the format to hand to
someone else.

## check.sh

Writes the text and the binary log, validates both, and validates the
text log against the wrong formula to see it refused.
