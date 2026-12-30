#!/bin/sh
# DRUP: the search writes what it learnt, the checker replays it
. "$(dirname "$0")/../tools/common.sh"

# the text log: readable, symbols for literals
$VARP --proof-output text --outdir $OUT --proof-file pigeon.drup \
      sat bj n=6 pigeon.varp > $OUT/run.txt 2>&1
expect "^% 0" $OUT/run.txt "pigeon n=6 is unsatisfiable"
$VARP validate -t text -f $OUT/pigeon.drup n=6 pigeon.varp > $OUT/text.txt 2>&1
expect "^VALIDATED" $OUT/text.txt "the text log replays against the formula"

# the binary log: the same steps, compressed
$VARP --proof-output binary --outdir $OUT --proof-file pigeon.bin \
      sat bj n=6 pigeon.varp > $OUT/run.bin.txt 2>&1
$VARP validate -t binary -f $OUT/pigeon.bin n=6 pigeon.varp > $OUT/binary.txt 2>&1
expect "^VALIDATED" $OUT/binary.txt "the binary log replays against the formula"

# a log checked against the wrong formula is refused
$VARP validate -t text -f $OUT/pigeon.drup n=7 pigeon.varp > $OUT/wrong.txt 2>&1
expect "^INVALID" $OUT/wrong.txt "the log of n=6 does not fit n=7"

# drat-trim reads the same text log when the formula is DIMACS; a
# varp formula has symbols, so the replay is varp's own
echo "ok: drup"
