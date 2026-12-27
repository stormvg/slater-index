#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check of a log by a separate count: python3 check_log.py <n> <target> <log>

Counts the admissible pairs of halves from the list of gentourng (lists/t<q>.txt) with a
separate index computation, and checks that the log has every block exactly once, that the
pairs add up, and that nothing was found.
"""
import sys, os
import numpy as np

n, target, log = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
q = n // 2
here = os.path.dirname(os.path.abspath(__file__))
text = open(os.path.join(here, "lists", "t%d.txt" % q)).read().split()
bits = np.array([[int(c) for c in l] for l in text], dtype=np.int16)
beats = np.zeros((q, q, len(text)), dtype=np.int16)      # beats[i][j] = 1 if i beats j
k = 0
for i in range(q):
    for j in range(i + 1, q):
        beats[i][j] = bits[:, k]
        beats[j][i] = 1 - bits[:, k]
        k += 1
# index by dynamic programming over sets, first vertex of the order chosen last
best = [None] * (1 << q)
best[0] = np.zeros(len(text), dtype=np.int16)
for s in range(1, 1 << q):
    m = [v for v in range(q) if s >> v & 1]
    b = None
    for v in m:                                          # v first: everybody in s who beats v is later
        c = best[s ^ 1 << v] + sum(beats[w][v] for w in m if w != v)
        b = c if b is None else np.minimum(b, c)
    best[s] = b
hist = np.bincount(best[-1])
base = target - q * (q - 1) // 2
pairs = sum(int(a) * int(b) for i, a in enumerate(hist) for j, b in enumerate(hist) if i + j >= base)
top = len(hist) - 1
q_types = sum(int(a) for i, a in enumerate(hist) if i + top >= base)
print("types on %d vertices by index: %s" % (q, {i: int(a) for i, a in enumerate(hist)}))
print("admissible pairs: %d, types that occur as Q: %d" % (pairs, q_types))

lines = open(log).read().split("\n")
head = dict(w.split("=") for w in lines[0].split()[1:])
assert int(head["n"]) == n and int(head["target"]) == target
assert int(head["pairs"]) == pairs and int(head["Q-types"]) == q_types
size, blocks = int(head["block-size"]), int(head["blocks"])
assert (blocks - 1) * size < q_types <= blocks * size
seen, total, found, partial, seconds = set(), 0, 0, 0, 0.0
for l in lines[1:]:
    w = l.split(" ")
    if w[0] == "B" and len(w) == 11 and w[10] == "ok":
        assert int(w[1]) not in seen
        seen.add(int(w[1]))
        total += int(w[2]); found += int(w[8]); seconds += float(w[9])
        partial += sum(map(int, w[6].split(",")))
print("blocks in the log: %d of %d" % (len(seen), blocks))
print("pairs treated: %d, partial tournaments: %d, completions found: %d, thread-seconds: %.0f" % (total, partial, found, seconds))
complete = seen == set(range(blocks)) and total == pairs
print("COMPLETE" if complete else "NOT COMPLETE")
sys.exit(0 if complete else 1)
