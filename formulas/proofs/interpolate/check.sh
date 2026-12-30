#!/bin/sh
# Interpolation: the proof is an inductive invariant, checked as a formula
. "$(dirname "$0")/../tools/common.sh"

# die hard: 6 litres cannot be measured with a 3 and a 5 litre jug.
# k-induction does not prove it within reach (the jug states loop),
# interpolation closes the reachable states at k=7
$VARP --timeout 600 --outdir $OUT bmc --interpolate true --k-max 10 \
      --invariant die_hard.cert.varp die_hard.varp > $OUT/die_hard.txt 2>&1
expect "^% TRUE" $OUT/die_hard.txt "reach B == 6 is proved by interpolation"
# the certificate: unsatisfiable means the invariant is inductive and implies the property
$VARP --timeout 600 sat bj $OUT/die_hard.cert.varp > $OUT/die_hard.cert.txt 2>&1
expect "^% 0" $OUT/die_hard.cert.txt "the die hard certificate is unsatisfiable"

# the island: states that are never reached but would violate the
# property; k-induction needs a k past the island's longest simple
# path (48 here), interpolation proves it at k=2 with the initial
# states alone
$VARP --timeout 120 --outdir $OUT bmc --interpolate true --k-max 6 \
      --invariant island.cert.varp island.varp > $OUT/island.txt 2>&1
expect "^% TRUE" $OUT/island.txt "the island invariant is proved by interpolation"
$VARP --timeout 120 sat bj $OUT/island.cert.varp > $OUT/island.cert.txt 2>&1
expect "^% 0" $OUT/island.cert.txt "the island certificate is unsatisfiable"
$VARP --timeout 120 bmc --induction true --k-max 6 island.varp > $OUT/island.ind.txt 2>&1
expect "^% UNKNOWN" $OUT/island.ind.txt "k-induction to k=6 does not prove it"

# a certificate with its invariant weakened to the initial states only is no proof
sed 's/^define itp_inv(t) true and$/define itp_inv(t) true and (((B(t) == 0) and (L(t) == 0))) or false and/' \
    $OUT/die_hard.cert.varp > $OUT/die_hard_weak.cert.varp
$VARP --timeout 600 sat bj $OUT/die_hard_weak.cert.varp > $OUT/die_hard_weak.txt 2>&1
expect "^% 1" $OUT/die_hard_weak.txt "the initial states alone are not inductive: a model"
echo "ok: interpolate"
