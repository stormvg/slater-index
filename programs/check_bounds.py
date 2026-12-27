#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""The upper bounds for the largest Slater index I(n), 20 <= n <= 31, in plain Python, standard library only.

    python3 check_bounds.py            all of them, about twenty minutes
    python3 check_bounds.py N          one of them, N = 20, 22, 24, 26, 28 or 30; it also gives the bound for N + 1

This is a second program for the last table of the paper, which was computed with "halves bounds".  The search for a pair
of halves is that of check14.py.

Let n be even, q = n/2 and h = q - 1.  A tournament T with n vertices, or the one with all arcs reversed, has at least q
vertices that lose at most h games.  If i(T) >= t, every set X of k such vertices satisfies

    i(X)  >=  need(k) := t - I(n - k) - h k + k(k-1)/2 ,                                                         (*)

because X can be ranked before all other vertices; an upper bound may take the place of I(n - k).  The program makes all
tournaments in which every set of vertices satisfies (*), up to isomorphism, by adding one vertex at a time.  If there is
none with q vertices, then I(n) < t.  In the case n = 22 one tournament with eleven vertices is left, the quadratic
residue tournament Q(11), and none with twelve.  So T has exactly eleven vertices that lose at most h games, and so has
the reversed tournament.  Both halves are therefore Q(11), which is isomorphic to its own reverse, and it remains to
search this pair.  For odd n = 2p + 1 the bound is that for 2p, plus p.
"""
import sys
from itertools import compress

from check14 import add, index_with_new, search_pair

KNOWN = [0, 0, 0, 1, 1, 3, 4, 7, 8, 12, 15, 20, 22, 28, 31, 38, 41, 49, 55, 64]                   # I(n) for n <= 19
EVEN = {20: 71, 22: 88, 24: 107, 26: 128, 28: 152, 30: 177}                                      # the bounds to be proved
COUNT = [bin(X).count("1") for X in range(1 << 16)]                                               # number of elements
SETS = [[X for X in range(1 << 16) if COUNT[X] == size] for size in range(17)]
BOUND = KNOWN + [EVEN[n - n % 2] + (n // 2 if n % 2 else 0) for n in range(20, 32)]


def invariants(T):
    """A number for every vertex of T that does not depend on the names of the vertices."""
    n = len(T)
    value = [hash(tuple(sorted(COUNT[T[x] & T[y]] for x in range(n)))) for y in range(n)]
    for _ in range(2):
        value = [hash((value[y], tuple(sorted(value[x] for x in range(n) if T[y] >> x & 1)),
                       tuple(sorted(value[x] for x in range(n) if not T[y] >> x & 1)))) for y in range(n)]
    return value


def isomorphic(A, a, B, b, image=()):
    """Can the vertices 0, 1, ... of A be mapped to those of B, one after the other?  a, b = the invariants."""
    v = len(image)
    return v == len(A) or any(
        a[v] == b[w] and w not in image and all((A[v] >> x & 1) == (B[w] >> y & 1) for x, y in enumerate(image))
        and isomorphic(A, a, B, b, image + (w,)) for w in range(len(B)))


def least(a, b, top):
    """The smaller value in every byte."""
    ge = ((a | top) - b) & top                                   # highest bit set where a >= b
    return a ^ ((a ^ b) & (ge - (ge >> 7)))


def new_rows(S, f, need):
    """The rows J such that S with a new vertex x that is beaten by J satisfies (*).  S itself satisfies (*).

    We may assume that no vertex loses more games than x.  For every set X of vertices of S an integer contains the index
    of X + x for all rows, one byte for each.  The vertex ranked first is x, which loses to J & X, or some v in X, which
    loses to S[v] & X and to x unless v is in J.  f[X] is the index of X."""
    m = len(S)
    most = max(COUNT[row] for row in S)
    worst = sum(1 << v for v in range(m) if COUNT[S[v]] == most)
    rows = [J for J in range(1 << m) if COUNT[J] > most or COUNT[J] == most and J & worst == worst]
    before = {0: 0}
    for size in range(1, m + 1):
        one = int.from_bytes(b"\x01" * len(rows), "little")
        top = one << 7
        has = [int.from_bytes(bytes(J >> v & 1 for J in rows), "little") for v in range(m)]
        table, good = {}, top
        for X in SETS[size]:
            if X >> m:
                break
            inside = [v for v in range(m) if X >> v & 1]
            best = f[X] * one + sum(has[v] for v in inside)
            for v in inside:
                best = least(best, before[X ^ 1 << v] + (COUNT[S[v] & X] + 1) * one - has[v], top)
            table[X] = best
            good &= (best | top) - need[size + 1] * one
        if good != top:                                          # some rows are excluded: remove them everywhere
            keep = good.to_bytes(len(rows), "little")
            size_before, rows = len(rows), list(compress(rows, keep))
            if not rows:
                break
            table = {X: int.from_bytes(bytes(compress(a.to_bytes(size_before, "little"), keep)), "little")
                     for X, a in table.items()}
        before = table
    return rows


def tournaments(n, t, most):
    """The tournaments with property (*): their numbers for 1, ..., most vertices, and the list for the last number > 0."""
    h = n // 2 - 1
    need = [0] + [max(0, t - BOUND[n - k] - h * k + k * (k - 1) // 2) for k in range(1, most + 1)]
    level, numbers, last = [((0,), 0)] if need[1] <= 0 else [], [], []         # tournaments with the table of their indices
    while level:
        numbers.append(len(level))
        last = [S for S, _ in level]
        if len(numbers) == most:
            break
        m, types = len(numbers), {}
        for S, f in level:
            for J in new_rows(S, f.to_bytes(1 << m, "little"), need):
                T = add(S, J)
                a = invariants(T)
                same = types.setdefault(tuple(sorted(a)), [])
                if not any(isomorphic(T, a, B, b) for B, b, _ in same):
                    same.append((T, a, f | index_with_new(f, T) << (8 << m)))
        level = [(T, f) for same in types.values() for T, _, f in same]
    return numbers, last


def residues(p):
    """The quadratic residue tournament: x beats y if y - x is a nonzero square modulo p."""
    squares = {x * x % p for x in range(1, p)}
    return tuple(sum(1 << x for x in range(p) if (y - x) % p in squares) for y in range(p))


def check(n):
    q, t = n // 2, EVEN[n] + 1
    numbers, last = tournaments(n, t, q + 1)
    print(f"n = {n}, t = {t}: tournaments with (*) and 1, 2, ... vertices: {' '.join(map(str, numbers))}", flush=True)
    if len(numbers) == q:                                         # one step more: all pairs of halves
        Q = residues(q)
        reverse = tuple(((1 << q) - 1) & ~row & ~(1 << x) for x, row in enumerate(Q))
        for T in last + [reverse]:
            if not isomorphic(T, invariants(T), Q, invariants(Q)):
                sys.exit("ERROR: this pair of halves was not expected")
        complete, placed = search_pair(Q, Q, t)
        print(f"    both halves are Q({q}): {placed} partial tournaments, {len(complete)} with index >= {t}", flush=True)
        if complete:
            sys.exit("ERROR: the bound is not proved")
    elif len(numbers) > q:
        sys.exit("ERROR: the bound is not proved")
    print(f"RESULT: I({n}) <= {EVEN[n]}, I({n + 1}) <= {EVEN[n]} + {q} = {BOUND[n + 1]}", flush=True)


if __name__ == "__main__":
    chosen = sys.argv[1:] or list(map(str, EVEN))
    if not set(chosen) <= set(map(str, EVEN)):
        sys.exit("usage: check_bounds.py [N] with N = 20, 22, 24, 26, 28 or 30")
    for n in chosen:
        check(int(n))
