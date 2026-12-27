# A second method for 14 vertices: adding one vertex at a time

This is another proof of I(14) ≤ 31. It uses neither the two halves of the paper nor any code of `programs/halves.cpp`.
It is slower (minutes instead of a tenth of a second). It shares two ideas with the paper: deleting a vertex, and the formula
for the index of all extensions by one vertex.

**Terms.** d⁺(v) and d⁻(v) are the numbers of wins and losses of the vertex v, i(T) is the Slater index. A tournament on
an odd number n of vertices is *regular* if every vertex has (n−1)/2 wins.

## Reduction

**Lemma 1.** i(T) ≤ i(T−v) + min(d⁺(v), d⁻(v)) for every vertex v.

*Proof.* Take a best ranking of T−v. Putting v first adds d⁻(v) backward arcs; putting v last adds d⁺(v). ∎

**Lemma 2.** (a) If n ≥ 4 is even, every tournament T on n vertices has a vertex v for which T−v is not regular.
(b) If n is odd and T is not regular, some vertex has min(d⁺(v), d⁻(v)) ≤ (n−3)/2.

*Proof.* (a) Suppose T−v is regular for every v, so all scores in T−v are n/2 − 1. Let u → w be any arc. In T−w the
vertex u has lost one win, so d⁺(u) = n/2 in T. In T−u the vertex w has lost no win, so d⁺(w) = n/2 − 1. Hence a vertex
that beats someone has score n/2, and a vertex that is beaten by someone has score n/2 − 1, so no vertex does both.
Then every vertex has score 0 or n−1. But at most one vertex can have score 0 and at most one can have score n−1, so
n ≤ 2, a contradiction. (b) Some score differs from (n−1)/2. If it is smaller, d⁺(v) ≤ (n−3)/2; if it is larger,
d⁻(v) ≤ (n−3)/2. ∎

**Corollary.** A tournament T₁₄ on 14 vertices with i(T₁₄) ≥ 32 contains subtournaments T₁₃ ⊃ T₁₂ ⊃ T₁₁ ⊃ T₁₀, each
obtained from the previous one by deleting one vertex, with

| step | rule used | largest possible loss | index at least |
|---|---|---|---|
| T₁₄ → T₁₃, not regular | Lemma 2(a); in T₁₄ min(d⁺,d⁻) ≤ 6 | 6 | 26 |
| T₁₃ → T₁₂ | Lemma 2(b) with n = 13 | 5 | 21 |
| T₁₂ → T₁₁, not regular | Lemma 2(a); in T₁₂ min(d⁺,d⁻) ≤ 5 | 5 | 16 |
| T₁₁ → T₁₀ | Lemma 2(b) with n = 11 | 4 | 12 |

So the following search meets every such T₁₄, up to isomorphism: start with all 10-vertex tournaments of index ≥ 12; add
one vertex in all possible ways and keep the results of index ≥ 16; again with index ≥ 21; again with index ≥ 26; add a
last vertex in all possible ways and look for index ≥ 32.

## The search

`programs/layers14.cpp`, log in `logs/layers14.txt`:

| vertices | index at least | bases | one-vertex extensions tested | tournaments kept (up to isomorphism) |
|---|---|---|---|---|
| 10 | 12 | 191,536 (all on 9 vertices) | 98,066,432 | 489,364 |
| 11 | 16 | 489,364 | 501,108,736 | 4,788,436 |
| 12 | 21 | 4,788,436 | 9,806,716,928 | 1,034,330 |
| 13 | 26 | 1,034,330 | 4,236,615,680 | 5,467,744 |
| 14 | 32 | 5,467,744 | 44,791,758,848 | **0** |

The lists for 10 and 12 vertices contain every tournament of the stated index. The main program confirms their lengths:
`halves search 10 12` and `halves search 12 21` also find 489,364 and 1,034,330 tournaments. The lists for 11 and 13 vertices
contain every non-regular one, which is all the proof needs, and every regular one of index at least 17 and 27. They miss
regular ones that lie exactly on the threshold.

The index of all 2^m extensions of a base B on m vertices is computed at once. If the new vertex x is beaten exactly by
the set I, and A is the set of the vertices ranked before x, the best total is h(A) + |A xor I|, where h(A) is the cost of
a best ranking of B that starts with the vertices of A. (x adds one backward arc for each vertex of A that it beats and
one for each vertex outside A that beats it.) So i(B+x) = min over A of h(A) + |A xor I|.

Build and run, in the main folder of the repository (25 minutes of processor time, six to nine minutes on four cores; 0.4 GB of memory):

    g++ -O3 -march=native -std=c++17 -pthread programs/layers14.cpp -o layers14
    ./layers14 4 14 18 23        # solved test case, seconds: I(12) <= 22
    ./layers14 4                 # the 14-vertex question
