#!/bin/sh
# VeriPB: a formula of cardinality rules, the proof as rup steps
. "$(dirname "$0")/../tools/common.sh"

$VARP --ops pb --veripb pigeon_rules --outdir $OUT sat bj pigeon_rules.varp > $OUT/run.txt 2>&1
expect "^% 0" $OUT/run.txt "pigeon_rules is unsatisfiable"
expect "^% veripb:" $OUT/run.txt "the OPB file and the proof were written"

# LRAT cannot state a rule: refused, not written
$VARP --ops pb --lrat pigeon_rules --outdir $OUT sat bj pigeon_rules.varp > $OUT/lrat.txt 2>&1
expect "LRAT cannot state" $OUT/lrat.txt "--lrat refuses a formula with rules"

# the independent checker: pseudo-Boolean unit propagation over the whole file
python3 -I $TOOLS/check_pbp.py $OUT/pigeon_rules.opb $OUT/pigeon_rules.pbp > $OUT/pbp.txt 2>&1
expect "^pbp: ok" $OUT/pbp.txt "check_pbp.py accepts the proof"

# a step made stronger than what propagation gives is refused
sed '5s/>= 1 ;/>= 2 ;/' $OUT/pigeon_rules.pbp > $OUT/pigeon_rules_bad.pbp
python3 -I $TOOLS/check_pbp.py $OUT/pigeon_rules.opb $OUT/pigeon_rules_bad.pbp > $OUT/bad.txt 2>&1
expect "^pbp: FAILED at line 5" $OUT/bad.txt "a tampered step is refused"

if have veripb; then
    veripb $OUT/pigeon_rules.opb $OUT/pigeon_rules.pbp > $OUT/veripb.txt 2>&1
    expect "succeeded" $OUT/veripb.txt "veripb accepts the proof"
else
    echo "skip: veripb is not installed (cargo install veripb)"
fi
echo "ok: veripb"
