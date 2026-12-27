#!/usr/bin/env python3
"""Write Slater/Data.lean: representatives of all tournaments with at most seven vertices, sorted by
Slater index, and for every extension by one vertex a permutation onto its representative.

Nothing in this file has to be trusted: Lean checks all of it (see Slater/Relabel.lean).

usage: make_data.py labels.txt Slater/Data.lean
labels.txt holds one code for each of the 456 tournaments with seven vertices: a numbering of the vertices, found by trial,
for which the search in Lean is short.  Any other numbering would give a correct but possibly longer search.

Code of a tournament: row j has j bits and starts at bit j(j-1)/2; bit i says that i beats j."""
import sys
from itertools import permutations

def arcs(code, n):
    """a[i][j] = does i beat j"""
    a = [[0] * n for _ in range(n)]
    for j in range(n):
        for i in range(j):
            v = code >> (j * (j - 1) // 2 + i) & 1
            a[i][j], a[j][i] = v, 1 - v
    return a

def code(a, order):
    c = 0
    for j, y in enumerate(order):
        for i, x in enumerate(order[:j]):
            c |= a[x][y] << (j * (j - 1) // 2 + i)
    return c

def index(a):
    n = len(a)
    into = [sum(a[i][j] << i for i in range(n)) for j in range(n)]
    best = [0] * (1 << n)
    for s in range(1, 1 << n):
        best[s] = min(best[s ^ 1 << y] + bin(into[y] & s).count("1") for y in range(n) if s >> y & 1)
    return best[-1]

def scores(a):
    return [sum(r) for r in a]

def isomorphism(c, d):
    """sigma with c[i][j] = d[sigma(i)][sigma(j)], or None"""
    n = len(c)
    sc, sd = scores(c), scores(d)
    if sorted(sc) != sorted(sd):
        return None
    sigma = []
    def extend():
        i = len(sigma)
        if i == n:
            return True
        for x in range(n):
            if x not in sigma and sc[i] == sd[x] and all(c[k][i] == d[sigma[k]][x] for k in range(i)):
                sigma.append(x)
                if extend():
                    return True
                sigma.pop()
        return False
    return sigma if extend() else None

def main():
    labels = [int(l.split()[0]) for l in open(sys.argv[1])]
    reps = {0: {0: [0]}}                       # vertices -> index -> codes
    order = {0: [0]}                           # vertices -> codes in the order used in Lean
    certs = {}
    for k in range(7):
        n = k + 1
        new = []                               # (code, arcs)
        if n == 7:
            new = [(c, arcs(c, 7)) for c in labels]
        ext = [[c | r << (k * (k - 1) // 2) for r in range(1 << k)] for c in order[k]]
        for row in ext:
            for d in row:
                a = arcs(d, n)
                if not any(isomorphism(b, a) for _, b in new if sorted(scores(b)) == sorted(scores(a))):
                    assert n < 7, "labels.txt is not complete"
                    new.append((d, a))
        by = {}
        for c, a in new:
            by.setdefault(index(a), []).append(c)
        reps[n] = by
        order[n] = [c for i in sorted(by, reverse=True) for c in by[i]]
        arcs_of = [arcs(c, n) for c in order[n]]
        certs[k] = []
        for row in ext:
            z = 0
            for r, d in enumerate(row):
                a = arcs(d, n)
                for t, b in enumerate(arcs_of):
                    s = isomorphism(b, a)
                    if s:
                        z |= (t | sum(x << (3 * i) for i, x in enumerate(s)) << 9) << (30 * r)
                        break
                else:
                    raise SystemExit("no representative found")
            certs[k].append(z)
        certs[k] = dict(zip(order[k], certs[k]))
        print(n, "vertices:", len(order[n]), "tournaments, by index", {i: len(by[i]) for i in sorted(by)}, file=sys.stderr)
    with open(sys.argv[2], "w") as f:
        f.write('''module

public import Mathlib.Data.Nat.Notation

/-!
# All tournaments with at most seven vertices

Written by `tools/make_data.py`; Lean checks everything that the proof uses about these numbers.

`reps k a` lists codes of the tournaments with `k` vertices and Slater index `a`, one for each
isomorphism type.  (Lean checks that the lists are complete and that the index is at most `a`; more
is not needed.)  `certs k a` contains one number for each of them: for each of the `2 ^ k` extensions
by one vertex, it gives the position in the list for `k + 1` vertices and a permutation (see
`Slater.stepOK`).
-/

@[expose] public section

namespace Slater

''')
        def lines(xs, ind, fmt=str, width=100):
            out, line = [], " " * ind + "["
            for i, x in enumerate(xs):
                w = fmt(x) + (", " if i < len(xs) - 1 else "]")
                if len(line) + len(w.rstrip()) > width:
                    out.append(line.rstrip()); line = " " * (ind + 1)
                line += w
            return "\n".join(out + [line])
        f.write("/-- `reps k a`: codes of the tournaments with `k` vertices and Slater index `a` -/\n")
        f.write("def reps : ℕ → ℕ → List ℕ\n")
        for n in range(8):
            for i in sorted(reps[n]):
                f.write("  | %d, %d =>\n%s\n" % (n, i, lines(reps[n][i], 4)))
        f.write("  | _, _ => []\n\n")
        f.write("/-- `certs k a`: one certificate for each entry of `reps k a`, see `Slater.stepOK` -/\n")
        f.write("def certs : ℕ → ℕ → List ℕ\n")
        for k in range(7):
            for i in sorted(reps[k]):
                f.write("  | %d, %d =>\n    [%s]\n" % (k, i, ",\n     ".join(hex(certs[k][c]) for c in reps[k][i])))
        f.write("  | _, _ => []\n\n")
        f.write("end Slater\n")

main()
