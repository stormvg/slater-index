# Output of the runs

All runs were made on rented servers with four cores (Intel Xeon, 2.1 or 2.3 GHz, AVX-512), Linux, GCC 13.3, Rust 1.100, Python 3.13 and Lean 4.37.1.
"Processor time" is summed over all threads.

| File | Content |
|---|---|
| `halves_test.txt` | self-test of the main program |
| `searches_up_to_14.txt` | main program: all rows of Table 3 of the paper with n ≤ 14, and the searches for the index I(n) itself |
| `search_16_42.log`, `search_18_56.log` | main program: the two long searches, one line for every finished block of pairs |
| `search_16_42.txt`, `search_18_56.txt` | the summaries that belong to them |
| `bounds_20_to_31.txt` | main program: upper bounds for 20 to 31 vertices |
| `check14.txt`, `check_bounds.txt`, `check_examples.txt` | the three Python programs |
| `more_examples.txt` | the doublings of the 1223 regular tournaments with 11 vertices and of the extremal tournament with ten vertices; the doubly regular tournaments with 15, 19 and 23 vertices |
| `layers14.txt` | the other method for n = 14 |
| `lean.txt` | the formal proof: build, comparison with the statement, all proof checkers |
| `second/run_16_42.log`, `second/run_18_56.log` | second program: the two long searches; `./slater2 report LOG` adds them up |
| `second/test_*.txt` | second program: output of `tests.sh` |
| `second/control_*.txt` | second program: tournaments of index 31, 41 and 55, found by local search, are found again from their pairs of halves |
| `second/recheck_16.txt` | second program: repetition of some blocks, see below |

**The log of a long search.** A line `block B pairs A found F largest M placed c1 c2 … cq.` says that all A pairs of halves of block B
were searched; F tournaments with the required index were found, and ck partial tournaments with k placed vertices were looked at (at
most M for one pair). The sums of a complete log are printed at once, without a new search, by the command that made it:

```bash
./halves search 16 42 4 logs/search_16_42.log
```

In the logs of the second program the last number of a line `B`, before the word `ok`, is the time in seconds that the block took. This is
elapsed time of one thread while the computer was busy with other programs, so the sum is several times larger than the processor time.
The other numbers are explained at the beginning of `programs/second/src/runner.rs` and in `programs/second/src/search.rs`
(`struct Counts`).

**Changes after the long searches of the main program.** The two searches were made with a version of `halves.cpp` that differs from the
published one in the handling of write errors, the largest size of the tables, the self-test and the command `bounds`; the search itself is
the same. With the published version every 59th block for n = 16 (44 of 2,553) and every 40th block for n = 18 (123 of 4,886) was searched
again; all these lines of the logs came out the same.

**A change during the run of the second program.** The first 577 of the 2,553 blocks for n = 16 were searched with an earlier version of the
second program. It did not yet have test (3′) described in `programs/second/src/search.rs`, which saves time and changes no count. A tenth
of these blocks was repeated with the final version, with the same counts (`second/recheck_16.txt`).
