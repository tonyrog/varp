#!/bin/sh
# VeriPB with weighted equalities: the known gap.  The equality
# rule's column propagator derives more than pseudo-Boolean unit
# propagation does, so a learnt clause that rests on it is not a
# rup step; the proof needs pol steps that varp does not write yet.
. "$(dirname "$0")/../tools/common.sh"

$VARP --ops pb --veripb factor --outdir $OUT sat bj n=509 factor.varp > $OUT/run.txt 2>&1
expect "^% 0" $OUT/run.txt "509 is prime: factor n=509 is unsatisfiable"
expect "^% veripb:" $OUT/run.txt "the OPB file and the proof were written"

# the first steps are rup, the one that leans on the equality's
# column reasoning is not
if python3 -I $TOOLS/check_pbp.py $OUT/factor.opb $OUT/factor.pbp > $OUT/pbp.txt 2>&1; then
    cat $OUT/pbp.txt
    echo "NOTE: the proof now checks by rup alone; update README.md, the gap is closed"
else
    cat $OUT/pbp.txt
    echo "xfail: as documented, a step beyond unit propagation (pol steps needed)"
fi
echo "ok: veripb_weighted (expected failure recorded)"
