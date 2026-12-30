# Interpolation: the proof is an inductive invariant

    varp bmc --interpolate true --k-max 10 --invariant out/die_hard.cert.varp die_hard.varp
    varp sat bj out/die_hard.cert.varp

`bmc --interpolate` proves a property of a transition system by
McMillan's method: each unsatisfiable bound is replayed as a proof
(`--proof-output memory` inside), and the proof is split into the
part about the first step and the rest; the Craig interpolant between
them is a formula over the state after one step that holds of every
successor of the states so far and excludes every violation within
the bound. Added to the states and iterated it reaches a fixpoint, a
set `R` closed under the transition relation. `R` is the proof.

`--invariant <file>` writes `R` as a varp file over the system:

    import "die_hard.varp";
    declare itp1_17(t), ...;              // the shared nodes of the interpolants
    define itp_defs(t) true and (itp1_17(t) == (...)) and ...;
    define itp_inv(t) true and ((B(t) == 0 and L(t) == 0) or ... );
    define itp_prop(t) true and not (B(t) == 6);
    (jugs_init(0) and itp_defs(0) and not itp_inv(0)) or
    (itp_defs(0) and itp_defs(1) and itp_inv(0) and jugs_next(1) and not itp_inv(1)) or
    (itp_defs(0) and itp_inv(0) and not itp_prop(0))

The formula is the negation of the three conditions of an inductive
invariant, so `% 0` from `varp sat bj` on it says: the initial states
are in `R`, a step from `R` stays in `R`, and `R` excludes the goal.
Nothing of the interpolation is involved in that check, only the
system file and bj. A dag node referred to more than once is a
declared variable defined by an equivalence (Tseitin): a `define` per
node would be inlined at every use, and for the die hard lemma that
text is 10^13 characters where the certificate is a megabyte.

## The two cases

**die hard, `reach B == 6`.** Six litres cannot be measured with a
3 and a 5 litre jug. Plain bmc can only say no bound up to `k-max`
reaches it; k-induction fails too, since the jug states loop and the
property is not inductive at any k the suite tries. Interpolation
proves it at `k=7` after nine images, in about four minutes on a
laptop (every image is a build, a search and a replay). The
certificate has 8 images and 2806 shared nodes, and bj refutes it in
six seconds.

**the island, `invariant !(st == 1)`.** A synthetic system
(`synth/bmcgen.erl`) with states that violate the property but are
never reached, on simple paths of 48 steps. k-induction needs k past
those paths and gives `% UNKNOWN` at `k-max 20`; interpolation finds
at `k=2` that the initial states are already closed, and the
certificate is the initial states alone.

## check.sh

Proves both, checks both certificates, sees k-induction give up on
the island, and weakens the die hard certificate to the initial
states alone to see it get a model: the initial states are not
inductive by themselves.
