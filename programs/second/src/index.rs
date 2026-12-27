// SPDX-License-Identifier: Apache-2.0
//! The Slater index computed in three separate ways, for the tests. The search itself uses only `index_table`, for the
//! halves P and Q; its own tables are in `cube.rs`.

use crate::tour::Tour;

/// Brute force: every order is written out and its backward arcs are counted.
pub fn index_by_orders(t: &Tour) -> u32 {
    fn count(t: &Tour, ord: &[usize]) -> u32 {
        let mut b = 0;
        for j in 0..ord.len() {
            for i in 0..j {
                // ord[i] is earlier, ord[j] later: backward if the later beats the earlier
                if t.inn[ord[i]] >> ord[j] & 1 == 1 {
                    b += 1;
                }
            }
        }
        b
    }
    fn go(t: &Tour, ord: &mut Vec<usize>, k: usize, best: &mut u32) {
        if k == ord.len() {
            *best = (*best).min(count(t, ord));
            return;
        }
        for i in k..ord.len() {
            ord.swap(k, i);
            go(t, ord, k + 1, best);
            ord.swap(k, i);
        }
    }
    let mut ord: Vec<usize> = (0..t.n).collect();
    let mut best = u32::MAX;
    go(t, &mut ord, 0, &mut best);
    best
}

/// Table of i(T[A]) for all vertex sets A: the last vertex a of the best order
/// of A pays for every vertex of A that it beats.
pub fn index_table(t: &Tour) -> Vec<u8> {
    let full = 1usize << t.n;
    let mut i = vec![0u8; full];
    for a_set in 1..full {
        let mut best = u8::MAX;
        for a in 0..t.n {
            if a_set >> a & 1 == 1 {
                let rest = a_set & !(1 << a);
                let beaten = (rest as u32 & !t.inn[a]).count_ones() as u8;
                best = best.min(i[rest] + beaten);
            }
        }
        i[a_set] = best;
    }
    i
}

pub fn index(t: &Tour) -> u32 {
    index_table(t)[(1usize << t.n) - 1] as u32
}

/// A different routine for re-checking found tournaments: depth-first search over
/// the orders from the front; a branch is cut when its cost reaches the best known
/// total or when the same set of placed vertices was reached before at no larger cost.
pub fn index_by_search(t: &Tour) -> u32 {
    fn go(
        t: &Tour,
        placed: u32,
        cost: u32,
        best: &mut u32,
        seen: &mut std::collections::HashMap<u32, u32>,
    ) {
        if cost >= *best {
            return;
        }
        let all = (1u32 << t.n) - 1;
        if placed == all {
            *best = cost;
            return;
        }
        if let Some(&c) = seen.get(&placed) {
            if c <= cost {
                return;
            }
        }
        seen.insert(placed, cost);
        // next vertex v pays for every unplaced vertex that beats it; cheapest first
        let mut next: Vec<(u32, usize)> = (0..t.n)
            .filter(|&v| placed >> v & 1 == 0)
            .map(|v| ((t.inn[v] & !placed).count_ones(), v))
            .collect();
        next.sort();
        for (c, v) in next {
            go(t, placed | 1 << v, cost + c, best, seen);
        }
    }
    let mut best = (t.n * t.n) as u32;
    let mut seen = std::collections::HashMap::new();
    go(t, 0, 0, &mut best, &mut seen);
    best
}
