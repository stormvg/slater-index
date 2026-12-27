#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact Slater index of the tournaments that give the lower bounds for 6 to 9, 14 to 19 and 22 to 25 vertices.

    python3 check_examples.py            standard library only, about a minute and a half, 1.2 GB of memory
    python3 check_examples.py small      only up to 19 vertices, less than a second

Let p be a prime number of the form 4k + 3 and S the set of the nonzero squares modulo p.  In the tournament Q(p) on the
integers modulo p, i beats j if j - i is in S.  The doubling D(p) has the 2p + 3 vertices i, i' (i modulo p), a, b, c:

    i beats j    if j - i is in S                      i beats a and b,     c beats i
    i' beats j'  if i - j is in S                      a and b beat i',     i' beats c
    i beats j'   if j - i is in S, else j' beats i     a beats b, b beats c, c beats a

Deleting c, then b, then a leaves tournaments with 2p + 2, 2p + 1 and 2p vertices.
"""
import sys

EXPECTED = {                                 # number of vertices: index
    3: {6: 4, 7: 7, 8: 8, 9: 12},
    7: {14: 31, 15: 38, 16: 41, 17: 49},
    11: {22: 84, 23: 95, 24: 100, 25: 112},
}
EXPECTED_SQUARES = {                         # Q(p), without its last vertex and complete
    19: {18: 55, 19: 64},
    23: {22: 81, 23: 92},
}


def require(condition, message):
    """Like assert, but also with the option -O of Python."""
    if not condition:
        sys.exit("ERROR: " + message)


def squares(p):
    """The matrix of Q(p); M[x][y] = 1 if x beats y."""
    S = {x * x % p for x in range(1, p)}
    return [[int((j - i) % p in S) for j in range(p)] for i in range(p)]


def doubling(p):
    """The matrix of D(p); the vertices are 0, ..., p-1, then 0', ..., (p-1)', then a, b, c."""
    Q = squares(p)
    a, b, c = 2 * p, 2 * p + 1, 2 * p + 2
    M = [[0] * (2 * p + 3) for _ in range(2 * p + 3)]
    for i in range(p):
        for j in range(p):
            M[i][j] = M[p + j][p + i] = Q[i][j]
            M[i][p + j] = Q[i][j]
            M[p + j][i] = 1 - Q[i][j]
        M[i][a] = M[i][b] = M[c][i] = 1
        M[a][p + i] = M[b][p + i] = M[p + i][c] = 1
    M[a][b] = M[b][c] = M[c][a] = 1
    return M


def indices(M):
    """The list whose entry k is the Slater index of the tournament on the first k vertices.

    For a set S of vertices let f(S) be the index of the tournament on S.  If y is ranked first in S, there is one
    backward arc for every vertex of S that beats y, so f(S) is the minimum of f(S - y) + (number of x in S that beat y).
    The table f for all subsets of the first m vertices is one long integer: byte number S is f(S), where S is read as a
    binary number.  All values stay below 128 (this is checked), so the highest bit of each byte is free for comparisons."""
    n = len(M)
    require(all(M[x][y] + M[y][x] == (x != y) for x in range(n) for y in range(n)), "not a tournament")
    most_losses = max(sum(M[x][y] for x in range(n)) for y in range(n))
    f, largest = 0, 0
    for m in range(n):                                   # from the first m vertices to the first m + 1
        size = 1 << m
        one = int.from_bytes(b"\x01" * size, "little")
        top = one << 7
        contains = [int.from_bytes((bytes(1 << v) + b"\x01" * (1 << v)) * (size >> v + 1), "little") for v in range(m)]
        beat = [sum(contains[x] for x in range(m) if M[x][v]) for v in range(m + 1)]   # number of x in S that beat v
        require(largest + 2 * most_losses < 128, "the values do not fit into 7 bits")
        g = f + beat[m]                                  # g(S) for f(S + m): first try m in front
        changed = True
        while changed:                                   # then try every v in S in front, until nothing changes
            before = g
            for v in range(m):
                inside = contains[v] * 127
                outside = one * 127 ^ inside
                new = (((g & outside) << (8 << v)) + beat[v] + one * M[m][v]) & inside         # g(S - v) + losses of v
                new |= outside                                                                # no choice: 127
                smaller = top ^ (((new | top) - g) & top)                                     # top bit where new < g
                g ^= (g ^ new) & (smaller - (smaller >> 7))
            changed = g != before
        largest = max(largest, max(g.to_bytes(size, "little")))
        f |= g << (8 << m)
    table = f.to_bytes(1 << n, "little")
    return [table[(1 << k) - 1] for k in range(n + 1)]


def main():
    if sys.argv[1:] not in ([], ["small"]):
        sys.exit("usage: check_examples.py [small]")
    small = len(sys.argv) > 1
    for name, tournament, table in (("D", doubling, EXPECTED), ("Q", squares, EXPECTED_SQUARES)):
        for p, expected in table.items():
            if small and max(expected) > 19:
                continue
            index = indices(tournament(p))
            for n, value in expected.items():
                print(f"{name}({p}), first {n} vertices: index {index[n]}", flush=True)
                require(index[n] == value, f"the index should be {value}")
    print("RESULT: I(14), ..., I(19) are at least 31, 38, 41, 49, 55, 64"
          + ("" if small else "; I(22), ..., I(25) are at least 84, 95, 100, 112"))


if __name__ == "__main__":
    main()
