#!/bin/sh
# LRAT: the replayed proof with hints, checkable by unit propagation alone
. "$(dirname "$0")/../tools/common.sh"

$VARP --lrat pigeon --outdir $OUT sat bj n=7 pigeon.varp > $OUT/run.txt 2>&1
expect "^% 0" $OUT/run.txt "pigeon n=7 is unsatisfiable"
expect "check ok" $OUT/run.txt "varp's own LRAT check (varp_lrat) accepts the proof"

# the independent checker: nothing of varp in it
python3 -I $TOOLS/check_lrat.py $OUT/pigeon.cnf $OUT/pigeon.lrat > $OUT/lrat.txt 2>&1
expect "^lrat: ok" $OUT/lrat.txt "check_lrat.py accepts the proof"

# a proof with its last step removed derives nothing
sed '$d' $OUT/pigeon.lrat > $OUT/pigeon_cut.lrat
python3 -I $TOOLS/check_lrat.py $OUT/pigeon.cnf $OUT/pigeon_cut.lrat > $OUT/cut.txt 2>&1
expect "never added" $OUT/cut.txt "a truncated proof is no refutation"

# the standard checkers, when installed
if have lrat-check; then
    lrat-check $OUT/pigeon.cnf $OUT/pigeon.lrat > $OUT/lrat-check.txt 2>&1
    expect "VERIFIED" $OUT/lrat-check.txt "lrat-check accepts the proof"
else
    echo "skip: lrat-check is not installed (drat-trim's lrat-check)"
fi
if have cake_lpr; then
    cake_lpr $OUT/pigeon.cnf $OUT/pigeon.lrat > $OUT/cake_lpr.txt 2>&1
    expect "s VERIFIED UNSAT" $OUT/cake_lpr.txt "cake_lpr accepts the proof"
else
    echo "skip: cake_lpr is not installed"
fi
echo "ok: lrat"
