#!/bin/sh
# VeriPB: clauses and cardinality rules in one formula
. "$(dirname "$0")/../tools/common.sh"

$VARP --ops pb --veripb pigeon_mixed --outdir $OUT sat bj pigeon_mixed.varp > $OUT/run.txt 2>&1
expect "^% 0" $OUT/run.txt "pigeon_mixed is unsatisfiable"
expect "^% veripb:" $OUT/run.txt "the OPB file and the proof were written"
# the OPB has both kinds: clauses as >= 1 and the rules after them
grep -c ">= 1 ;" $OUT/pigeon_mixed.opb > $OUT/clauses.txt
grep -c ">= -1 ;" $OUT/pigeon_mixed.opb > $OUT/rules.txt
echo "constraints >= 1 (the clauses and the at-least-one halves): $(cat $OUT/clauses.txt), at-most-one halves (>= -1): $(cat $OUT/rules.txt)"

python3 -I $TOOLS/check_pbp.py $OUT/pigeon_mixed.opb $OUT/pigeon_mixed.pbp > $OUT/pbp.txt 2>&1
expect "^pbp: ok" $OUT/pbp.txt "check_pbp.py accepts the proof"

if have veripb; then
    veripb $OUT/pigeon_mixed.opb $OUT/pigeon_mixed.pbp > $OUT/veripb.txt 2>&1
    expect "succeeded" $OUT/veripb.txt "veripb accepts the proof"
else
    echo "skip: veripb is not installed (cargo install veripb)"
fi
echo "ok: veripb_mix"
