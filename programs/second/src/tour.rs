// SPDX-License-Identifier: Apache-2.0
//! Tournaments, canonical forms and the lists of isomorphism types.
//!
//! A tournament on the vertices 0..n is stored by its in-sets:
//! `inn[v]` is the set (bit mask) of the vertices that beat v.

use std::collections::BTreeMap;

pub const MAXN: usize = 20;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Tour {
    pub n: usize,
    pub inn: [u32; MAXN],
}

impl Tour {
    pub fn empty() -> Tour {
        Tour { n: 0, inn: [0; MAXN] }
    }
    /// The tournament with one more vertex, beaten exactly by the vertices of `s`.
    pub fn add_vertex(&self, s: u32) -> Tour {
        let mut t = *self;
        let v = self.n;
        t.inn[v] = s;
        for a in 0..v {
            if s >> a & 1 == 0 {
                t.inn[a] |= 1 << v; // v beats a
            }
        }
        t.n = v + 1;
        t
    }
    /// All arcs reversed.
    pub fn reversed(&self) -> Tour {
        let mut t = *self;
        let all = (1u32 << self.n) - 1;
        for v in 0..self.n {
            t.inn[v] = all & !self.inn[v] & !(1 << v);
        }
        t
    }
    /// Induced subtournament; the vertices keep their relative order.
    pub fn induced(&self, m: u32) -> Tour {
        let vs: Vec<usize> = (0..self.n).filter(|&v| m >> v & 1 == 1).collect();
        self.relabel(&vs)
    }
    /// The tournament whose vertex i is the old vertex vs[i].
    pub fn relabel(&self, vs: &[usize]) -> Tour {
        let mut t = Tour::empty();
        t.n = vs.len();
        for (i, &v) in vs.iter().enumerate() {
            for (j, &w) in vs.iter().enumerate() {
                if self.inn[v] >> w & 1 == 1 {
                    t.inn[i] |= 1 << j;
                }
            }
        }
        t
    }
    /// Every pair of vertices has exactly one arc and there are no loops.
    pub fn is_valid(&self) -> bool {
        for v in 0..self.n {
            if self.inn[v] >> v & 1 == 1 || self.inn[v] >> self.n != 0 {
                return false;
            }
            for w in 0..v {
                if (self.inn[v] >> w & 1) == (self.inn[w] >> v & 1) {
                    return false;
                }
            }
        }
        true
    }
    pub fn loss(&self, v: usize) -> usize {
        self.inn[v].count_ones() as usize
    }
    /// Text form: in-sets in hexadecimal, separated by commas.
    pub fn text(&self) -> String {
        let s: Vec<String> = (0..self.n).map(|v| format!("{:x}", self.inn[v])).collect();
        s.join(",")
    }
    pub fn parse(s: &str) -> Tour {
        let mut t = Tour::empty();
        for (i, w) in s.trim().split(',').enumerate() {
            t.inn[i] = u32::from_str_radix(w, 16).expect("bad tournament text");
            t.n = i + 1;
        }
        assert!(t.is_valid());
        t
    }
}

/// Refine an ordered partition (colour of every vertex = number of vertices in
/// earlier cells) until every two vertices of one cell have the same number of
/// in-neighbours in every cell. Only isomorphism-invariant data are used.
/// Returns the number of cells.
fn refine(t: &Tour, col: &mut [u8; MAXN]) -> usize {
    let n = t.n;
    let mut cells = 0;
    loop {
        // masks of the cells
        let mut mask = [0u32; MAXN];
        for v in 0..n {
            mask[col[v] as usize] |= 1 << v;
        }
        let mut key = [(0u128, 0usize); MAXN];
        for v in 0..n {
            let mut k = col[v] as u128;
            for c in 0..n {
                if mask[c] != 0 {
                    k = k << 5 | (t.inn[v] & mask[c]).count_ones() as u128;
                }
            }
            key[v] = (k, v);
        }
        key[..n].sort_unstable();
        let mut now = 0;
        let mut c = 0;
        for i in 0..n {
            if i == 0 || key[i].0 != key[i - 1].0 {
                now += 1;
                c = i;
            }
            col[key[i].1] = c as u8;
        }
        if now == cells {
            return cells;
        }
        cells = now;
    }
}

/// Canonical form of a tournament.
pub struct Canon {
    /// the canonical representative: old.relabel(&order[..n])
    pub t: Tour,
    pub order: [usize; MAXN],
    /// order of the automorphism group
    pub aut: u64,
}

fn leaves(t: &Tour, col: &[u8; MAXN], cells: usize, best: &mut Option<Canon>) {
    let n = t.n;
    if cells == n {
        let mut order = [0usize; MAXN];
        for v in 0..n {
            order[col[v] as usize] = v;
        }
        let r = t.relabel(&order[..n]);
        match best {
            Some(b) if b.t < r => {}
            Some(b) if b.t == r => b.aut += 1,
            _ => *best = Some(Canon { t: r, order, aut: 1 }),
        }
        return;
    }
    // first cell with more than one vertex
    let mut size = [0u8; MAXN];
    for v in 0..n {
        size[col[v] as usize] += 1;
    }
    let c = (0..n).find(|&c| size[c] > 1).unwrap();
    for v in 0..n {
        if col[v] as usize == c {
            // v stays at position c, the rest of the cell moves behind it
            let mut col2 = *col;
            for w in 0..n {
                if w != v && col[w] as usize == c {
                    col2[w] = c as u8 + 1;
                }
            }
            let cells2 = refine(t, &mut col2);
            leaves(t, &col2, cells2, best);
        }
    }
}

/// The smallest relabelled tournament over all leaves of the tree "refine, then single
/// out each vertex of the first cell that is not a single vertex". The tree is defined
/// by isomorphism-invariant rules, so isomorphic tournaments get the same result. The
/// automorphism group acts freely on the leaves, and two leaves give the same relabelled
/// tournament exactly if an automorphism maps one to the other: hence the number of
/// leaves with the smallest result is the order of the group.
pub fn canon(t: &Tour) -> Canon {
    let mut col = [0u8; MAXN];
    let cells = refine(t, &mut col);
    let mut best = None;
    leaves(t, &col, cells, &mut best);
    best.unwrap()
}

/// All isomorphism types on n vertices with the orders of their automorphism
/// groups, made by adding one vertex in all ways to all types on n-1 vertices.
pub fn types(n: usize) -> Vec<(Tour, u64)> {
    let mut cur: Vec<(Tour, u64)> = vec![(Tour::empty(), 1)];
    for m in 0..n {
        let threads = 4;
        let chunk = (cur.len() + threads - 1) / threads;
        let parts: Vec<BTreeMap<Tour, u64>> = std::thread::scope(|sc| {
            let hs: Vec<_> = cur
                .chunks(chunk)
                .map(|c| {
                    sc.spawn(move || {
                        let mut found = BTreeMap::new();
                        for (t, _) in c {
                            for s in 0..1u32 << m {
                                let c = canon(&t.add_vertex(s));
                                found.insert(c.t, c.aut);
                            }
                        }
                        found
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut all = BTreeMap::new();
        for p in parts {
            all.extend(p);
        }
        cur = all.into_iter().collect();
    }
    cur
}

/// Mass formula: the numbers n!/|Aut| of labelled copies must add up to 2^(n choose 2).
pub fn mass_is_right(n: usize, list: &[(Tour, u64)]) -> bool {
    let fact: u128 = (1..=n as u128).product();
    let sum: u128 = list.iter().map(|(_, a)| fact / *a as u128).sum();
    list.iter().all(|(_, a)| fact % *a as u128 == 0) && sum == 1u128 << (n * n.saturating_sub(1) / 2)
}
