# LRAT: the replayed proof with hints

    varp --lrat pigeon --outdir out sat bj n=7 pigeon.varp
    python3 tools/check_lrat.py out/pigeon.cnf out/pigeon.lrat

`--lrat <base>` turns on the in-memory log, replays it after the
search and writes two files: `pigeon.cnf`, the formula as the replay
held it, folded at level 0 and numbered 1..N in varp's variable
numbers, and `pigeon.lrat`, one line per learnt clause

    134 -4 9 8 7 31 32 33 0 12 57 88 0

that is: the new clause's id, its literals, `0`, the ids of the
clauses it follows from, `0`. The hints are in propagation order:
under the negation of the new clause, each hint is unit and assigns
its last literal, the final hint is falsified. The last line adds the
empty clause. varp checks the files itself before answering (`%
lrat: ... check ok`).

## Why this format

With the hints the checker needs no search and no clause database
to speak of: it walks the hints and propagates. That is small enough
to be written independently in an afternoon (`tools/check_lrat.py`)
or to be verified formally (`cake_lpr`). The price is paid by the
prover, who must know the antecedents of every learnt clause; varp
gets them from the replay, where the conflict's implication graph
names them. LRAT states clauses only: a formula with rules
(`--ops pb`) is refused, and `--veripb` is the format for it.

## check.sh

Writes the proof, checks it with varp's own checker, with
`check_lrat.py`, and with `lrat-check` and `cake_lpr` when they are
installed; then cuts the last step off and sees the truncated proof
refused.
