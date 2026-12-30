#!/usr/bin/env python3
"""An LRAT checker independent of varp.

    check_lrat.py formula.cnf proof.lrat

The cnf is DIMACS, clauses numbered 1..N in order.  Every line of the
proof is either an addition

    <id> <lit> ... 0 <hint> ... 0

or a deletion

    <id> d <id> ... 0

An addition is checked by unit propagation over its hints alone:
under the negation of the new clause, each hint in turn must be unit
(then its last literal is assigned) or falsified (then the step is
proved and the remaining hints are ignored).  Nothing else is
propagated, so a wrong or missing hint fails the step.  The proof is
accepted when every step checks and the empty clause was added.
Exit code 0 for a verified refutation, 1 otherwise.
"""
import sys

def read_cnf(path):
    clauses = {}
    nid = 0
    cur = []
    for line in open(path):
        if line.startswith(('c', 'p', '%')) or not line.strip():
            continue
        for tok in line.split():
            lit = int(tok)
            if lit == 0:
                nid += 1
                clauses[nid] = cur
                cur = []
            else:
                cur.append(lit)
    return clauses, nid

def check_step(clauses, lits, hints):
    # the negation of the new clause
    val = {}
    for l in lits:
        if val.get(-l) is True or val.get(l) is False:
            return "the clause is a tautology"
        val[-l] = True
        val[l] = False
    for h in hints:
        if h not in clauses:
            return "hint %d is not a clause" % h
        unassigned = []
        satisfied = False
        for l in clauses[h]:
            v = val.get(l)
            if v is True:
                satisfied = True
                break
            if v is None:
                unassigned.append(l)
        if satisfied:
            return "hint %d is satisfied, not unit" % h
        if not unassigned:
            return None            # falsified: the step is proved
        if len(unassigned) > 1:
            return "hint %d is not unit" % h
        l = unassigned[0]
        val[l] = True
        val[-l] = False
    return "the hints run out before a conflict"

def main(cnf_path, lrat_path):
    clauses, nid = read_cnf(cnf_path)
    refuted = False
    steps = 0
    for lno, line in enumerate(open(lrat_path), 1):
        toks = line.split()
        if not toks:
            continue
        sid = int(toks[0])
        if len(toks) > 1 and toks[1] == 'd':
            for t in toks[2:]:
                d = int(t)
                if d == 0:
                    break
                clauses.pop(d, None)
            continue
        if sid in clauses or sid <= nid:
            return fail(lno, "id %d is not new" % sid)
        rest = [int(t) for t in toks[1:]]
        z = rest.index(0)
        lits, hints = rest[:z], rest[z + 1:]
        if hints and hints[-1] == 0:
            hints = hints[:-1]
        err = check_step(clauses, lits, hints)
        if err:
            return fail(lno, err)
        clauses[sid] = lits
        steps += 1
        if not lits:
            refuted = True
    if not refuted:
        print("lrat: %d steps check, but the empty clause was never added" % steps)
        return 1
    print("lrat: ok, %d original clauses, %d steps, the empty clause derived" % (nid, steps))
    return 0

def fail(lno, msg):
    print("lrat: FAILED at line %d: %s" % (lno, msg))
    return 1

if __name__ == '__main__':
    if len(sys.argv) != 3:
        print(__doc__)
        sys.exit(2)
    sys.exit(main(sys.argv[1], sys.argv[2]))
