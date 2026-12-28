# The largest Slater index of tournaments with up to 19 vertices

A *tournament* is a directed graph with exactly one arc between any two vertices. Its *Slater index* is the least number of arcs
whose reversal makes it transitive. Let I(n) be the largest Slater index of a tournament with n vertices
([OEIS A003141](https://oeis.org/A003141)). This repository contains the programs and the data for the values

| n | 14 | 15 | 16 | 17 | 18 | 19 |
|---|---|---|---|---|---|---|
| **I(n)** | **31** | **38** | **41** | **49** | **55** | **64** |
| known before | 31–32 | 38–39 | 41–44 | 49–52 | 55–58 | 64–67 |

a formal proof in Lean of the values for n ≤ 15, and the complete lists of the tournaments that attain I(n) for 3 ≤ n ≤ 15. It
also contains tournaments with 22 and 23 vertices of index 84 and 95 (largest values known before: 82 and 93), and better upper
bounds for 20 ≤ n ≤ 31.

Tournaments with the indices in the table were known; new, as far as a search in December 2026 shows, are the upper bounds, one
common construction for n = 14 to 17, and the lists for n = 12 to 15. (Searched were zbMATH Open, Crossref, OpenAlex, arXiv, HAL,
Numdam, Zenodo and the OEIS, but not MathSciNet and Google Scholar.)

Author: Anton Storm van's Gravesande. The paper is in [`paper/`](paper/).

- Paper on Hexagon: https://hexagonmath.org/2612.09736
- Permanent copy at Software Heritage (the state cited in the paper): [swh:1:dir:417c7cd7448114cb3306512fc10487ace8efdbe4](https://archive.softwareheritage.org/swh:1:dir:417c7cd7448114cb3306512fc10487ace8efdbe4)

## What each value rests on

| Statement | Basis |
|---|---|
| I(n) for n ≤ 15 | formal proof in Lean 4, checked by the Lean kernel and by four other proof checkers ([`lean/`](lean/)) |
| I(16) ≤ 41, I(18) ≤ 55 | exhaustive search by two programs in different languages that share no code. Both use the method of the paper; the second was written in a separate session of the AI system named below, which was given the method and the results to be confirmed, but not the first program |
| I(17) ≤ 49, I(19) ≤ 64 | the line above and I(2p+1) ≤ I(2p) + p (Erdős and Moon 1965) |
| I(16) ≥ 41, …, I(19) ≥ 64, I(22) ≥ 84, I(23) ≥ 95 | explicit tournaments; their index is computed by `programs/check_examples.py` |
| the lists of extremal tournaments | exhaustive search, not part of the formal proof. The lists for n = 8, 10, 12 and 14 were found by both programs; those for odd n follow from them by Lemma 4(c) of the paper. The numbers for n ≤ 11 agree with the literature |
| the upper bounds for 20 ≤ n ≤ 31 | the values above and a short search by two programs that share no code, `halves bounds` and `programs/check_bounds.py` |

## Check it yourself

You need Python 3.8 or later, and GCC 11 or later or Clang for the C++ programs. They are fastest on a processor with AVX2 (most
PCs since about 2015).

```bash
python3 programs/check_examples.py small
```

computes the index of the tournaments with 14 to 19 vertices in less than a second; without `small` also those with 22 to
25 vertices (a minute and a half, 1.2 GB of memory).

```bash
python3 programs/check14.py
```

shows in less than a minute, in plain Python, that no tournament with 14 vertices has index 32 or more.

```bash
g++ -O3 -march=native -Wno-psabi -std=c++17 -pthread programs/halves.cpp -o halves
```

builds the main program. Then

```bash
./halves test
```

runs its self-test (a few seconds), and

```bash
./halves search 14 32
```

repeats the search for n = 14 in a fraction of a second. `./halves search 16 43` and `./halves search 18 58` show in a few
seconds each that I(16) ≤ 42 and I(18) ≤ 57; these are already better than the bounds known before.
`./halves search 16 42 4 log16.txt` and `./halves search 18 56 4 log18.txt` repeat the two long searches on four threads (3.1 hours of
processor time each, summed over the threads); after an interruption the same command continues where the log ends.

```bash
./halves bounds
```

proves the upper bounds for 20 to 31 vertices (about a minute). `python3 programs/check_bounds.py` does the same in plain Python in about
twenty minutes; a single case is often much faster, for example `python3 programs/check_bounds.py 24` (a few seconds).

```bash
bash programs/make_lists.sh
```

makes the lists of extremal tournaments in `data/` again (about a minute).

The formal proof is checked in the folder `lean/`; see [`lean/README.md`](lean/README.md).

## Contents

| | |
|---|---|
| `paper/` | the paper ([PDF](paper/slater.pdf) and LaTeX source) |
| `programs/halves.cpp` | main program: search over pairs of halves, extension by a vertex, index, bounds for 20 to 31 vertices, self-test |
| `programs/second/` | second program for the same searches, in Rust ([description](programs/second/README.md)) |
| `programs/check14.py` | the search for n = 14 in plain Python |
| `programs/check_bounds.py` | the upper bounds for 20 to 31 vertices in plain Python |
| `programs/check_examples.py` | the lower bounds |
| `programs/make_lists.sh` | makes the lists of extremal tournaments in `data/` |
| `programs/more_examples.cpp` | index of the tournaments in a list, or of their doublings, with up to 28 vertices (used in Sections 3 and 8 of the paper) |
| `programs/layers14.cpp` | another method for n = 14: adding one vertex at a time ([`docs/layers14.md`](docs/layers14.md)) |
| `data/` | the extremal tournaments, and the regular tournaments with 11 vertices ([format](data/README.md)) |
| `logs/` | the complete output of the runs |
| `lean/` | the formal proof for n ≤ 15; the statement is in [`lean/Challenge.lean`](lean/Challenge.lean) |
| `.github/workflows/` | checks that run on GitHub: the formal proof after every change of `lean/`, and, when it is started by hand, the machine check of the [Palomar registry](https://palomar-registry.org) of formal proofs |

## Method in brief

Let T be a tournament with n = 2q vertices and index at least t, and write i(X) for the index of the tournament that T induces on a
set X of vertices. A vertex is *low* if at most q−1 others beat it. T or its reverse has at least q low vertices; let P be q of them
and Q the rest. For every subset U of P, with k = |P∖U|, rank P∖U first and then Q∪U. This gives an inequality of Bermond (1972),

    i(Q∪U) ≥ t − i(P∖U) − (q−1)k + k(k−1)/2 .

The program runs through all pairs of isomorphism types for P and Q that satisfy it for U = ∅ and puts the vertices of P back
one after the other. At every stage it requires the inequality for the vertices placed so far together with each single vertex
that is still missing; so it is used for subsets U of every size. The details and the proofs are in the paper.

## Earlier work

The values for n ≤ 13, the bounds for n = 14 and 15 and the splitting inequality are due to K. B. Reid (1969), J.-C. Bermond
(1972) and J. Hardouin Duparc (1975); the upper bounds known before for n = 16 and 17 to H. A. Jung (1970), for n = 18 and 19 to
Hardouin Duparc; the doubling of doubly regular tournaments to K. B. Reid and E. Brown (1972). Tournaments of index 31 and 38 were
first given by Hardouin Duparc (1975), of index 55 and 64 by J.-C. Bermond and Y. Kodratoff (1976), of index 41 and 49 by
D. X. Gunananthan (2026). The paper gives the exact references.

## Authorship and use of AI

The author chose the problem, directed the work and reviewed the paper, and takes full responsibility for its content. Under this
direction, the AI system Claude developed the arguments, programs and formal proof, searched the literature and drafted the texts. The
programs, data and formal proof are public here, so that the results can be checked independently.

## Licence and citation

[Apache License 2.0](LICENSE); the text of the paper in `paper/` may also be used under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Please cite the paper; see [`CITATION.cff`](CITATION.cff).
