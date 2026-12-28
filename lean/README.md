# Formal proof: the largest Slater index of a tournament with n vertices for all n ≤ 15

A *tournament* is a directed graph with exactly one arc between any two vertices; think of a round robin without draws. Its
*Slater index* is the least number of arcs whose reversal makes it transitive, in other words the least number of results that
disagree with a ranking. Let I(n) be the largest Slater index of a tournament with n vertices
([OEIS A003141](https://oeis.org/A003141)). This folder contains a complete proof in Lean 4 of the following values.

| n | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| I(n) | 0 | 0 | 0 | 1 | 1 | 3 | 4 | 7 | 8 | 12 | 15 | 20 | 22 | 28 | **31** | **38** |

**What was known.** I(n) for n ≤ 9 is due to K. B. Reid (1969), for n = 10 and 11 to J.-C. Bermond (1972), who also stated the upper
bounds 22 and 28 for n = 12 and 13. J. Hardouin Duparc (1975) found tournaments that attain these two bounds, and proved
31 ≤ I(14) ≤ 32 and 38 ≤ I(15) ≤ 39. The survey of I. Charon and O. Hudry (2010) has the same bounds. The proof here shows that the
lower bounds are the true values. It follows the paper in [`../paper/`](../paper/). A search of zbMATH Open, Crossref, OpenAlex, arXiv,
HAL, Numdam, Zenodo and the OEIS in December 2026 found no earlier proof that I(14) = 31 or I(15) = 38; MathSciNet and Google Scholar
were not searched.

**What is not proved here.** The paper also gives I(16) to I(19), lists of the tournaments that attain I(n), and bounds for n ≥ 20.
These results rest on the programs of this repository ([overview](../README.md#what-each-value-rests-on)); they are not formalized.

**Who uses these numbers.** P. Erdős and J. W. Moon (1965) asked for the complementary number n(n−1)/2 − I(n), the largest k such that
every tournament with n vertices contains k arcs without a directed cycle, and gave bounds for it. J. Spencer
([1971](https://doi.org/10.1002/net.3230010204), [1980](https://doi.org/10.1007/BF02017965)) and W. Fernandez de la Vega
([1983](https://doi.org/10.1016/0095-8956(83)90060-6)) showed that n(n−1)/4 − I(n) is of order n^(3/2); exact values are known only for
small n. Bermond conjectured in 1972 that I(2p+1) = I(2p) + p; the earlier values confirm this for p ≤ 6, the values proved here also for
p = 7. As Bermond noted, the conjecture implies that for odd n every tournament with the largest index is regular, that is, each vertex
beats (n−1)/2 others. I(n) also appears in work on the linear ordering problem, and it is the constant M in the index t = 1 − s/M by which
ecologists measure the intransitivity of competition between n species ([Petraitis 1979](https://doi.org/10.1086/283539)); the formula for
M given there does not hold for n ≥ 7 ([Laird and Schamp 2018](https://doi.org/10.1086/696266)).

## The statement

To know what has been proved it is enough to read [`Challenge.lean`](Challenge.lean): 64 lines with four definitions (tournament,
transitive, reversed arcs, Slater index) and the theorem

```lean
theorem largest_slaterIndex (n : Fin 16) :
    IsGreatest {k | ∃ T : Tournament (Fin n), T.slaterIndex = k}
      (![0, 0, 0, 1, 1, 3, 4, 7, 8, 12, 15, 20, 22, 28, 31, 38] n)
```

`IsGreatest S v` means that v lies in S and that no element of S is larger. So the theorem says for n = 0, …, 15: entry n of the list
is the Slater index of some tournament with n vertices, and no tournament with n vertices has a larger one. The vertices are named
0, …, n−1 (`Fin n`); as the index does not depend on the names, this covers all tournaments with n vertices.

The definitions use two functions of Mathlib that have a conventional value where they are not meant to be used: `Set.ncard`, the number
of elements, is 0 for an infinite set, and `sInf` is 0 for the empty set of natural numbers. Neither case occurs here: the number of
vertices is finite, and every finite set of vertices carries a transitive tournament.

## Check it

With [elan](https://lean-lang.org/install/) installed, in this folder:

```bash
lake exe cache get
```

```bash
lake build
```

The first command downloads the compiled Mathlib (about 8 GB on disk). The second checks the whole proof with the kernel of Lean, in
about one minute on four processor cores and with up to 2 GB of memory for each process. One warning is intended: `Challenge.lean` states
the theorem and leaves the proof out (`sorry`); the proof is in [`Solution.lean`](Solution.lean).

The following comparison needs Linux with [bubblewrap](https://github.com/containers/bubblewrap) (`sudo apt install bubblewrap`), a
sandbox that keeps the files from doing anything else on the computer. It should start without the results of an earlier build, and not
as administrator:

```bash
rm -rf .lake/build
```

```bash
lake comparator --paranoid
```

It builds both files, and confirms that `Solution.lean` proves exactly the statement of `Challenge.lean` and uses no axioms except the
three standard ones, `propext`, `Classical.choice` and `Quot.sound`; in particular `native_decide` is not used. Then it has the exported
proof checked once more by the kernel of Lean and by the four other proof checkers that are distributed with it:
[lean4lean](https://github.com/digama0/lean4lean), [nanoda](https://github.com/ammkrn/nanoda_lib),
[con-leche](https://github.com/leanprover/con-leche) and its port [con-ron](https://github.com/leanprover/con-ron) to Rust. (The last two
were themselves written by AI, con-leche by Claude, under the supervision of J. Breitner.) At the end it prints `Your solution is okay!`.
This takes six to seven minutes. If bubblewrap reports `Permission denied` or `Operation not permitted`, as it does on Ubuntu 24.04 with its
standard settings, allow it until the next restart with `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`.

A complete output of both commands is in [`../logs/lean.txt`](../logs/lean.txt), and
[`../.github/workflows/lean.yml`](../.github/workflows/lean.yml) repeats them on GitHub after every change of this folder.

## How the proof goes

There are more than 2.8 · 10^16 tournaments with 14 vertices up to isomorphism ([OEIS A000568](https://oeis.org/A000568)). The proof does
not list them; it splits the vertices into two halves and searches the arcs between them.

**Rankings.** For a ranking of the vertices, call an arc *backward* if the lower placed vertex beats the higher placed one. The Slater
index is the least number of backward arcs of a ranking (`Main.lean`). Everything else is about backward arcs.

**The inequality.** Let T have 2q vertices, and suppose that every ranking has at least t backward arcs. A vertex is *low* if at most
q−1 others beat it. T or the tournament with all arcs reversed has at least q low vertices, and reversing all arcs does not change the
index; so let P consist of q low vertices, and let Q be the rest. Write i(X) for the Slater index of the tournament that T induces on a
set X of vertices. For a subset U of P, with k = |P∖U|, rank P∖U first and then Q∪U, each in a best order. At most
(q−1)k − k(k−1)/2 arcs go from Q∪U to P∖U, since the vertices of P∖U are low and beat each other k(k−1)/2 times. Hence

    i(Q∪U) ≥ t − i(P∖U) − (q−1)k + k(k−1)/2 .        (∗)

This is an inequality of Bermond (1972, pp. 11–12), applied to the set P∖U. For U = ∅ it says that i(P) + i(Q) ≥ t − q(q−1)/2.

**The search.** There are complete lists of the tournaments with at most seven vertices up to isomorphism, sorted by their index. For
each list and each way to add a vertex to one of its members, a stored permutation leads to a member of the next list; the kernel checks
these certificates, and that no listed tournament has a larger index than stated (`Relabel.lean`, `Data.lean`, `Small.lean`). For a pair
(P, Q) from the lists that satisfies (∗) with U = ∅, a program adds the vertices of P to Q one after the other. For each of them it tries
every subset of Q that can still be the set of the vertices of Q that beat it. At the start these are the subsets for which the vertex is
low and (∗) holds with U = this vertex alone; after every step the program keeps, for each vertex that is still missing, only those for
which (∗) holds with U = the vertices placed so far and this one. If no subset is left for some vertex, this case is closed. In place of
the numbers i(·) in (∗) the program uses the number of backward arcs of some ranking of the same set, which is at least as large; so what
fails with these numbers is impossible. `Checker.lean` contains the program; `Lanes.lean`, `Tables.lean` and `Search.lean` prove that it
is correct: if it closes all cases, no tournament with these two halves needs t backward arcs. It is evaluated by the kernel
(`decide +kernel` in `Compute/`). To make this fast, a table with one byte for every set of vertices is stored as one large natural
number.

**Even n.** For n = 2, 4 and 8 no pair (P, Q) satisfies (∗) with U = ∅ and t one more than the claimed value; for n = 6, 10 and 12 the
pairs in which both halves have the largest possible index remain, and the search refutes them.

**n = 14.** Suppose that every ranking has at least 32 backward arcs. First, (∗) with U = ∅ and the search exclude all pairs in which P
has an index of at most 6. So any seven low vertices form one of the two tournaments with seven vertices and index 7; both are regular,
that is, each vertex beats three of the others. Eight low vertices are then impossible: if any seven of them form a regular tournament,
each of the eight would have to beat all or none of the seven others, but also three or four of them. So at most seven vertices are low.
The same holds for the reversed tournament, and every vertex is low in exactly one of the two; therefore both halves are regular with
index 7. The search refutes the four pairs that remain (`Fourteen.lean`; this is Proposition 9 of the paper).

**Odd n.** A vertex that is put first or last, whichever is better, adds at most q backward arcs to a ranking of 2q other vertices. Hence
I(2q+1) ≤ I(2q) + q (Erdős and Moon 1965; `bound_succ` in `Halves.lean`).

**Lower bounds.** For each odd n from 3 to 15 there is an explicit tournament with index I(n), and without its last vertex it has index
I(n−1). The kernel checks a table with the best number of backward arcs for every set of vertices (`Examples.lean`).

## The files

| File | Content |
|---|---|
| `Challenge.lean` | the definitions and the statement, without proof |
| `Solution.lean` | the same statement with its proof, which is `Slater.table` in `Slater/Main.lean` |
| `comparator.json` | settings of `lake comparator` |
| `formalization.yaml` | sources, authorship, use of AI and limits, in the format of the Palomar registry |
| `Slater/Defs.lean` | the definitions of `Challenge.lean` once more |
| `Slater/Order.lean` | rankings (lists of vertices), backward arcs, the inequality, adding a vertex |
| `Slater/Lanes.lean` | a table with one byte for every set of vertices as one natural number |
| `Slater/Checker.lean` | the program |
| `Slater/Tables.lean`, `Search.lean` | the program is correct |
| `Slater/Relabel.lean`, `Data.lean`, `Small.lean` | complete lists of the tournaments with up to seven vertices, with certificates |
| `Slater/Halves.lean` | from pairs of halves to all tournaments; odd n |
| `Slater/Compute/*.lean` | the runs of the program |
| `Slater/Fourteen.lean` | the case analysis for 14 vertices |
| `Slater/Examples.lean` | the lower bounds |
| `Slater/Main.lean` | translation into the definitions, and all values together |

`python3 tools/make_data.py tools/labels.txt Slater/Data.lean` writes `Slater/Data.lean` again. `labels.txt` contains one numbering of
the vertices for each of the 456 tournaments with seven vertices, found by trial, for which the search is short. `tools/make_examples.py`
prints the codes used in `Slater/Examples.lean`. Nothing in these scripts has to be trusted: Lean checks everything that the proof uses.

## Sources and other formal proofs

- P. Erdős and J. W. Moon, On sets of consistent arcs in a tournament, Canad. Math. Bull. 8 (1965), 269–271.
  [doi:10.4153/CMB-1965-017-1](https://doi.org/10.4153/CMB-1965-017-1)
- K. B. Reid, On sets of arcs containing no cycles in a tournament, Canad. Math. Bull. 12 (1969), 261–264.
  [doi:10.4153/CMB-1969-032-x](https://doi.org/10.4153/CMB-1969-032-x)
- J.-C. Bermond, Ordres à distance minimum d'un tournoi et graphes partiels sans circuits maximaux, Math. sci. hum. 37 (1972), 5–25.
  [Numdam](https://www.numdam.org/item/MSH_1972__37__5_0/)
- J. Hardouin Duparc, Quelques résultats sur « l'indice de transitivité » de certains tournois, Math. sci. hum. 51 (1975), 35–41.
  [Numdam](https://www.numdam.org/item/MSH_1975__51__35_0/)
- I. Charon and O. Hudry, An updated survey on the linear ordering problem for weighted or unweighted tournaments, Ann. Oper. Res. 175
  (2010), 107–158. [doi:10.1007/s10479-009-0648-7](https://doi.org/10.1007/s10479-009-0648-7)

A search in December 2026 found no other formal proof of a value of I(n). Related are formal proofs about the *Slater set*, the set of
the vertices that come first in some best ranking:
[PALOMAR-2026-12-06-000078](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000078),
[PALOMAR-2026-12-07-000041](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000041) and
[PALOMAR-2026-12-08-000013](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000013) give tournaments with 18, 177 and 204
vertices in which it is disjoint from other solution sets, and
[doi:10.5281/zenodo.25490629](https://doi.org/10.5281/zenodo.25490629) shows that 14 is the least number of vertices of a tournament
with disjoint Banks and Slater sets. They answer other questions, and nothing from them is used here.


## Authorship, review, licence

Author and maintainer: Anton Storm van's Gravesande. The author chose the problem, directed the work, reviewed the Lean files and the paper that
describes the proof, and takes full responsibility for the content. Under this direction, the AI system Claude developed the formal proof:
the definitions, the statement, all proofs, the comments and this text. Separate sessions of the AI system compared the definitions and the
statement with the literature and checked the files of this folder. The author understands the paper fully and the Lean proofs in part. A
review by an independent person has not taken place yet.

[Apache License 2.0](../LICENSE).
