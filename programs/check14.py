#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""No tournament on 14 vertices has Slater index 32 or more: a check in plain Python, standard library only.

    python3 check14.py                 n = 14, target 32: finds nothing, less than a minute
    python3 check14.py N T             N = 6, 8, 10 or 12: all tournaments with N vertices and index >= T up to
                                       isomorphism, for example "10 15" (1 tournament) or "12 22" (10, some minutes)

The method is that of halves.cpp and of the paper, but nothing is shared with that program: the small tournaments are
generated and counted here, and the tables are long integers with one byte per vertex set.  The number of partial
tournaments (102920 for n = 14) differs a little from that of halves.cpp (102072), because vertices with equally many
possible rows are taken in a different order.

The Slater index i(T) is the least number of backward arcs over all rankings of T; an arc is backward if the vertex
further down beats the one further up.  Let n = 2q and h = q - 1.  At least q vertices of T, or of T with all arcs
reversed, lose at most h games; let P be q of them, Q the other q vertices.  For a subset U of P with k = |P - U| rank
P - U first and then Q + U, both in the best way: at most h k - k(k-1)/2 arcs lead from Q + U to P - U.  Hence

    i(Q + U)  >=  tau(U) := t - i(P - U) - h k + k(k-1)/2       for all U, if i(T) >= t.                          (*)

For all pairs (P, Q) of isomorphism types that satisfy (*) for the empty set, the vertices of P are added to Q one
after the other, with all possible rows (the set of vertices of Q that beat the new vertex).  After each step (*) is
tested for the placed vertices together with each single vertex that is still missing.
"""
import sys
from functools import lru_cache
from itertools import groupby, permutations, product
from math import factorial


# ---------------------------------------------------------------------------------------------------------------------
# Tournaments are tuples T: T[y] is the set of the vertices that beat y, as a bit mask.
# ---------------------------------------------------------------------------------------------------------------------
def add(T, row):
    """T with a new vertex that is beaten by the vertices in row."""
    n = len(T)
    return tuple(T[x] | (0 if row >> x & 1 else 1 << n) for x in range(n)) + (row,)


def relabelled(T, order):
    place = {x: i for i, x in enumerate(order)}
    return tuple(sum(1 << place[x] for x in range(len(T)) if T[y] >> x & 1) for y in order)


def canonical(T):
    """The smallest copy of T whose vertices are sorted by their number of losses, and the number of its symmetries."""
    losses = [bin(row).count("1") for row in T]
    vertices = sorted(range(len(T)), key=lambda x: losses[x])
    groups = [list(g) for _, g in groupby(vertices, key=lambda x: losses[x])]
    copies = [relabelled(T, sum(map(list, choice), [])) for choice in product(*map(permutations, groups))]
    best = min(copies)
    return best, copies.count(best)


def types(q):
    """One tournament of every isomorphism type with q vertices; the list is checked for completeness."""
    symmetries = {(0,): 1}
    for m in range(1, q):
        symmetries = dict(canonical(add(T, row)) for T in symmetries for row in range(1 << m))
    # a type with s symmetries has q!/s labelled copies, and there are 2^(q(q-1)/2) labelled tournaments in all
    if sum(factorial(q) // s for s in symmetries.values()) != 2 ** (q * (q - 1) // 2):
        sys.exit("ERROR: the list of types is not complete")
    return sorted(symmetries)


def slater_index(T):
    """Recursion over the subsets S: the first vertex y of a ranking of S loses to T[y] & S, all of them backward."""
    f = [0]
    for S in range(1, 1 << len(T)):
        f.append(min(f[S ^ 1 << y] + bin(T[y] & S).count("1") for y in range(len(T)) if S >> y & 1))
    return f


# ---------------------------------------------------------------------------------------------------------------------
# Tables: a table with one value for every subset S of m vertices is an integer whose byte number S is that value.
# All values are below 128, so tables are added with +, and the highest bit of each byte is free for comparisons.
# ---------------------------------------------------------------------------------------------------------------------
@lru_cache(None)
class Cube:
    """Constants for the tables over the subsets of m vertices."""

    def __init__(self, m):
        self.m = m
        size = 1 << m
        self.one = int.from_bytes(b"\x01" * size, "little")
        self.top = self.one << 7
        self.has = [int.from_bytes(bytes(S >> v & 1 for S in range(size)), "little") for v in range(m)]  # 1 if v in S
        self.pairs = int.from_bytes(bytes(bin(S).count("1") * (bin(S).count("1") - 1) // 2 for S in range(size)), "little")

    def count(self, M):
        """The table |S & M|."""
        return sum(self.has[v] for v in range(self.m) if M >> v & 1)

    def least(self, a, b):
        """The smaller value for every S."""
        ge = ((a | self.top) - b) & self.top           # highest bit set where a >= b
        mask = ge - (ge >> 7)                          # 0x7f there, 0 elsewhere
        return a ^ ((a ^ b) & mask)


def index_with_new(f, T):
    """f = indices of all subsets of the vertices below the last vertex m of T.  Result: indices of S + {m}."""
    m = len(T) - 1
    cube = Cube(m)
    X = f + cube.count(T[m])                           # m is ranked first
    cost = [cube.count(T[v]) + (cube.one if T[v] >> m & 1 else 0) for v in range(m)]
    while True:                                        # another vertex v is ranked first, until nothing changes
        before = X
        for v in range(m):
            has = cube.has[v] * 127
            step = (((X & ~(cube.has[v] * 255)) << (8 << v)) + cost[v]) & has | (has ^ cube.one * 127)
            X = cube.least(X, step)
        if X == before:
            return X


def insertion(f, T):
    """D[J] = index of T + x, if exactly the vertices in J beat x.

    A = set of the vertices ranked above x.  Backward arcs: f[A] + f[V - A], the arcs from V - A to A (all arcs into A
    except the |A|(|A|-1)/2 inside), and |A xor J| at x.  The minimum over A is taken one vertex at a time."""
    m = len(T)
    cube = Cube(m)
    reverse = int.from_bytes(f.to_bytes(1 << m, "little"), "big")                      # f[V - A]
    D = f + reverse - cube.pairs
    for v in range(m):
        D += cube.has[v] * bin(T[v]).count("1")
    for v in range(m):
        low = (cube.one ^ cube.has[v]) * 255                                           # the sets without v
        a, b = D & low, D >> (8 << v) & low
        D = cube.least(a, (b + cube.one) & low) | cube.least(b, (a + cube.one) & low) << (8 << v)
    return D


# ---------------------------------------------------------------------------------------------------------------------
def search_pair(P, Q, t):
    """All tournaments with the halves P and Q that satisfy (*), and the number of partial tournaments."""
    q = len(P)
    h = q - 1
    full = (1 << q) - 1
    fP = slater_index(P)
    f0 = int.from_bytes(bytes(slater_index(Q)), "little")
    placed, complete = 0, []

    def tau(U):
        k = bin(full & ~U).count("1")
        return t - fP[full & ~U] - h * k + k * (k - 1) // 2

    def place(T, f, order, rows):
        """T = Q and the vertices of P in order; f = its table of indices; rows[p] = the rows still to be tested for p."""
        nonlocal placed
        D = insertion(f, T).to_bytes(1 << len(T), "little")
        U = sum(1 << x for x in order)
        left = {}
        for p in rows:
            above = sum(1 << q + i for i, x in enumerate(order) if P[p] >> x & 1)
            need = tau(U | 1 << p)
            left[p] = [row | above for row in rows[p] if D[row | above] >= need]
            if not left[p]:
                return
        p = min(left, key=lambda x: len(left[x]))                                      # fewest possibilities first
        rest = {x: [row & full for row in left[x]] for x in left if x != p}
        for row in left[p]:
            placed += 1
            E = add(T, row)
            if rest:
                place(E, f | index_with_new(f, E) << (8 << len(T)), order + [p], rest)
            else:                                                                      # complete, and (*) holds for U = P
                complete.append(E)

    if slater_index(Q)[full] >= tau(0):
        place(Q, f0, [], {p: [row for row in range(1 << q) if bin(row).count("1") + bin(P[p]).count("1") <= h] for p in range(q)})
    return complete, placed


def search(n, t):
    q = n // 2
    halves = [(T, slater_index(T)[-1]) for T in types(q)]
    pairs = placed = 0
    found = {}
    for Q, iQ in halves:
        for P, iP in halves:
            if iP + iQ >= t - q * (q - 1) // 2:
                pairs += 1
                complete, number = search_pair(P, Q, t)
                placed += number
                for T in complete:
                    index = slater_index(T)[-1]
                    if index < t:
                        sys.exit("ERROR: a tournament of smaller index was found")
                    found[canonical(T)[0]] = index
    return len(halves), pairs, placed, found


def main():
    try:
        n, t = map(int, sys.argv[1:] or ("14", "32"))
    except ValueError:
        n = t = 0
    if n not in (6, 8, 10, 12, 14) or t < 1:
        sys.exit("usage: check14.py [N T] with N = 6, 8, 10 or 12 and T >= 1")
    if n == 14 and t < 32:
        sys.exit("The tournaments with 14 vertices and index 31 are found by halves.cpp; here they would take too much memory.")
    number, pairs, placed, found = search(n, t)
    print(f"{number} types of tournaments with {n // 2} vertices, {pairs} pairs (P, Q), {placed} partial tournaments")
    reverse = {canonical(tuple(((1 << n) - 1) & ~row & ~(1 << x) for x, row in enumerate(T)))[0]: i for T, i in found.items()}
    found.update(reverse)
    for T in sorted(found):
        print("index", found[T], "losses to:", *T)
    print(f"RESULT: {len(found) or 'no'} tournament{'' if len(found) == 1 else 's'} with {n} vertices and Slater index >= {t}")


if __name__ == "__main__":
    main()
