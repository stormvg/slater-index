#!/usr/bin/env python3
"""The codes in Slater/Examples.lean: one tournament of large Slater index for every odd number n of vertices up to 15.
Without its last vertex it is the example for n - 1.

Nothing here has to be trusted: Lean computes the index of every example itself.

    python3 tools/make_examples.py       prints n, the code and its origin

Code of a tournament on the vertices 0, ..., n-1: bit j(j-1)/2 + i (for i < j) says that i beats j."""


def code(n, beats):
    return sum(1 << j * (j - 1) // 2 + i for j in range(n) for i in range(j) if beats(i, j))


# i beats j if j - i is in the set (modulo n); for 3, 7 and 11 these are the nonzero squares
CIRCULANT = {3: {1}, 5: {1, 2}, 7: {1, 2, 4}, 9: {1, 3, 4, 7}, 11: {1, 3, 4, 5, 9}}

# n = 13: one of the two tournaments of index 28.  The rotation 0-1-2, 3-4-5, 6-7-8, 9-10-11 is an automorphism.
# BEATS_13[x] = the vertices that x beats
BEATS_13 = {0: {1, 4, 5, 6, 11, 12},
            1: {2, 3, 5, 7, 9, 12},
            2: {0, 3, 4, 8, 10, 12},
            3: {0, 5, 7, 9, 10, 11},
            4: {1, 3, 8, 9, 10, 11},
            5: {2, 4, 6, 9, 10, 11},
            6: {1, 2, 3, 4, 7, 10},
            7: {0, 2, 4, 5, 8, 11},
            8: {0, 1, 3, 5, 6, 9},
            9: {0, 2, 6, 7, 10, 12},
            10: {0, 1, 7, 8, 11, 12},
            11: {1, 2, 6, 8, 9, 12},
            12: {3, 4, 5, 6, 7, 8}}


def doubling(i, j):
    """n = 15: the vertices 0, ..., 6, then 0', ..., 6', then a (the tournament D_1(Q_7) of the paper)."""
    S = {1, 2, 4}
    if j == 14:
        return i < 7
    if j < 7 or i < 7:                       # i and j in the first copy, or i in the first and j in the second
        return (j - i) % 7 in S
    return (i - j) % 7 in S


if __name__ == "__main__":
    for n, D in CIRCULANT.items():
        print(n, hex(code(n, lambda i, j: (j - i) % n in D)), "circulant", sorted(D))
    print(13, hex(code(13, lambda i, j: j in BEATS_13[i])), "see BEATS_13")
    print(15, hex(code(15, doubling)), "doubling of the squares modulo 7")
