# The tournaments of largest Slater index with 3 to 15 vertices

`extremal_NN.txt` contains one tournament of every isomorphism type with NN vertices and Slater index I(NN), one per line.

| n | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| I(n) | 1 | 1 | 3 | 4 | 7 | 8 | 12 | 15 | 20 | 22 | 28 | 31 | 38 |
| number of tournaments | 1 | 3 | 1 | 4 | 2 | 66 | 8 | 1 | 1 | 10 | 2 | 56 | 12 |

**Format.** A line is the part of the 0/1 matrix above the diagonal, row by row: the entries (1,2), (1,3), …, (1,n), (2,3), …,
(n−1,n). The entry (x,y) is 1 if vertex x beats vertex y. This is the format of the program `gentourng` of nauty. For example,
`101` is the cyclic tournament 1 → 2 → 3 → 1.

The lists are made by `programs/make_lists.sh`. With a tournament T they also contain the reverse of T (as an isomorphic
copy). The numbers up to n = 11 agree with those given by Bermond (1972) and Hardouin Duparc (1975).

`regular_11.txt` contains the 1223 regular tournaments with 11 vertices in the same format, made with nauty
(`gentourng -d5D5 11 | sort`). It is input for `programs/more_examples.cpp`.
