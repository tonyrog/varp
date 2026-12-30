#!/usr/bin/env python3
"""A checker for the VeriPB proofs varp writes, independent of varp.

    check_pbp.py formula.opb proof.pbp

It covers the subset of VeriPB 2.0 that varp emits: `f N` loads the
N constraints of the OPB file (ids 1..N, an equality counting as two),
`rup C ;` derives the constraint C by reverse unit propagation over
the whole database (any hints after the `;` are ignored: this checker
propagates everything itself, which is what VeriPB does for an
unhinted step), `del id` removes a constraint, `conclusion UNSAT : id`
names a contradiction.  Propagation is pseudo-Boolean: a constraint
sum a_i l_i >= d with slack s = (sum of a_i over the literals not
false) - d is in conflict when s < 0 and forces every unassigned
literal with a_i > s.  Exit code 0 for a verified refutation.
"""
import sys
from collections import defaultdict

class Checker:
    def __init__(self):
        self.vars = {}
        self.db = {}            # id -> (terms, degree) with terms [(coef, lit)], coef > 0
        self.occ = defaultdict(set)   # lit -> ids of constraints containing lit
        self.next_id = 1

    def lit(self, name):
        neg = name.startswith('~')
        if neg:
            name = name[1:]
        v = self.vars.setdefault(name, len(self.vars) + 1)
        return -v if neg else v

    def normalize(self, terms, degree):
        # negative coefficients: -a x  ==  a ~x - a
        out = []
        for a, l in terms:
            if a < 0:
                out.append((-a, -l))
                degree += -a
            elif a > 0:
                out.append((a, l))
        return out, degree

    def parse_constraint(self, toks):
        # "+1 x1 -2 ~x3 >= 1" (the trailing ';' removed), '=' allowed
        terms = []
        i = 0
        while toks[i] not in ('>=', '=', '<='):
            a = int(toks[i].replace('+', '', 1)) if toks[i][0] in '+-' else int(toks[i])
            terms.append((a, self.lit(toks[i + 1])))
            i += 2
        op = toks[i]
        d = int(toks[i + 1].rstrip(';'))
        return terms, op, d

    def add(self, terms, degree):
        terms, degree = self.normalize(terms, degree)
        cid = self.next_id
        self.next_id += 1
        self.db[cid] = (terms, degree)
        for a, l in terms:
            self.occ[l].add(cid)
        return cid

    def add_parsed(self, terms, op, d):
        if op == '>=':
            return self.add(terms, d)
        if op == '<=':
            return self.add([(-a, l) for a, l in terms], -d)
        # equality: two constraints, as VeriPB numbers them
        self.add(terms, d)
        return self.add([(-a, l) for a, l in terms], -d)

    def delete(self, cid):
        terms, _ = self.db.pop(cid)
        for a, l in terms:
            self.occ[l].discard(cid)

    def propagate(self, val, queue):
        """val: lit -> True/False (both polarities kept); queue: ids to look at.
        Returns True on a conflict."""
        while queue:
            cid = queue.pop()
            if cid not in self.db:
                continue
            terms, d = self.db[cid]
            slack = sum(a for a, l in terms if val.get(l) is not False) - d
            if slack < 0:
                return True
            for a, l in terms:
                if a > slack and val.get(l) is None:
                    val[l] = True
                    val[-l] = False
                    queue.extend(self.occ[-l])
        return False

    def rup(self, terms, degree):
        """is sum terms >= degree implied by unit propagation?"""
        terms, degree = self.normalize(terms, degree)
        # the negation: sum a_i l_i <= degree - 1, i.e. sum a_i ~l_i >= sum a_i - degree + 1
        neg = ([(a, -l) for a, l in terms], sum(a for a, _ in terms) - degree + 1)
        val = {}
        tmp = self.next_id      # a temporary id, not stored
        self.db[tmp] = neg
        for a, l in neg[0]:
            self.occ[l].add(tmp)
        try:
            queue = [tmp] + list(self.db.keys())
            return self.propagate(val, queue)
        finally:
            del self.db[tmp]
            for a, l in neg[0]:
                self.occ[l].discard(tmp)

def main(opb_path, pbp_path):
    ck = Checker()
    loaded = 0
    for line in open(opb_path):
        line = line.strip()
        if not line or line.startswith('*'):
            continue
        terms, op, d = ck.parse_constraint(line.split())
        ck.add_parsed(terms, op, d)
        loaded = ck.next_id - 1
    contradiction = None
    steps = 0
    for lno, line in enumerate(open(pbp_path), 1):
        toks = line.split()
        if not toks or toks[0] == '*':
            continue
        if toks[0] == 'pseudo-Boolean':
            continue
        if toks[0] == 'f':
            n = int(toks[1]) if len(toks) > 1 else loaded
            if n != loaded:
                return fail(lno, "f %d but the OPB file has %d constraints" % (n, loaded))
            continue
        if toks[0] in ('rup', 'u'):
            body = toks[1:]
            if ';' in body:
                body = body[:body.index(';')]
            else:
                body[-1] = body[-1].rstrip(';')
            terms, op, d = ck.parse_constraint(body)
            if op != '>=':
                return fail(lno, "only >= is derived by rup here")
            if not ck.rup(terms, d):
                return fail(lno, "not implied by unit propagation: " + ' '.join(body))
            cid = ck.add(terms, d)
            steps += 1
            if not terms and d >= 1:
                contradiction = cid
            continue
        if toks[0] in ('del', 'delc', 'deld'):
            ids = toks[2:] if toks[1] == 'id' else toks[1:]
            for t in ids:
                if t.isdigit():
                    ck.delete(int(t))
            continue
        if toks[0] == 'output':
            continue
        if toks[0] == 'conclusion':
            if toks[1] != 'UNSAT':
                return fail(lno, "conclusion %s is not checked here" % toks[1])
            cid = int(toks[3]) if len(toks) > 3 else contradiction
            if cid not in ck.db or ck.db[cid][0] or ck.db[cid][1] < 1:
                return fail(lno, "constraint %s is not a contradiction" % cid)
            contradiction = cid
            continue
        if toks[0] == 'end':
            continue
        return fail(lno, "unknown step " + toks[0])
    if contradiction is None:
        print("pbp: %d steps check, but no contradiction was derived" % steps)
        return 1
    print("pbp: ok, %d constraints loaded, %d rup steps, contradiction %d" % (loaded, steps, contradiction))
    return 0

def fail(lno, msg):
    print("pbp: FAILED at line %d: %s" % (lno, msg))
    return 1

if __name__ == '__main__':
    if len(sys.argv) != 3:
        print(__doc__)
        sys.exit(2)
    sys.exit(main(sys.argv[1], sys.argv[2]))
