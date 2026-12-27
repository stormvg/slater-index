# The second program

A second search for tournaments with n = 2q vertices (6 ≤ n ≤ 18) and Slater index at least t, in Rust and without external
packages. It was written in a separate session of the AI system that also wrote the main program. That session was given the conditions
that follow from the splitting inequality (Proposition 7 of the paper), the idea of testing all rows of a vertex at once, and the results
to be confirmed. It was not given `halves.cpp` and was told not to look at it. The two programs share no code.

What is different:

- the number of defeats of every vertex of P is fixed in advance, and the inequality is used with the sum of these numbers instead of
  (q−1)k;
- pairs of vertices of P are tested with a table that is made once for every type of Q;
- the table for all rows of a new vertex is made from two other tables, the least costs from the empty set to a set A and from A to the
  whole vertex set, which are extended with every placed vertex;
- the list of the types is checked by counting labelled copies.

The lists of the types are made in the same way as in the main program: a vertex is added in all ways, and isomorphic tournaments are
recognized by a canonical form.

So the numbers of partial tournaments differ from those of the main program, but the numbers of pairs of halves and the results can be
compared. The method is described at the beginning of `src/search.rs` and `src/cube.rs`.

## Build and run

You need the Rust compiler (version 1.100 was used). In this folder,

```bash
sh build.sh
```

builds `slater2`, `slater2-check` (the same with additional checks while it runs) and `control`.

```bash
./slater2 run 14 32 log14.txt 4
```

searches n = 14 on four threads, in less than a second. `./slater2 run 16 42 log16.txt 4` and `./slater2 run 18 56 log18.txt 4` are the
two long searches (more than an hour and less than half an hour of processor time). After an interruption the same command continues where
the log ends.
`./slater2 report log16.txt` adds up a log, and `./slater2 recheck log16.txt 4 10` repeats every tenth block of it and compares all counts.

## Tests

```bash
sh tests.sh
```

runs all tests (about a quarter of an hour; needs `gentourng`, a program of [nauty](https://pallini.di.uniroma1.it/)). Among other things
they compare the search for n = 10 with the index of all 9,733,056 tournaments with ten vertices, and hide random tournaments with
up to 18 vertices in their pair of halves and look for them.

```bash
python3 check_log.py 16 42 log16.txt
```

checks that a log is complete; it counts the pairs of halves again in Python with NumPy, from the lists that `tests.sh` has made with nauty.

```bash
./control 18 55 60 1 2 9
```

looks for tournaments of large index at random (here: 18 vertices, index 55 or more, 60 seconds, random numbers from 1, at most 2 tournaments,
symmetry of order 9), and lets the search find each of them again from its pair of halves.

The outputs of the runs for the paper are in [`logs/second/`](../../logs/second/).
