// SPDX-License-Identifier: Apache-2.0
//! Positive controls at full size. A separate program that uses the same search module.
//!
//! control <n> <goal> <seconds> <seed> <pairs> [order]
//! 1. Local search. Without <order>: take a vertex out of a tournament and put it back with
//!    the best of all 2^(n-1) possible in-sets. With <order> = 3, 5, 7, 9, ...: tournaments with an
//!    automorphism of that order (cycles of this length, the other vertices fixed), changed
//!    by turning round one or two orbits of arcs. Collects tournaments with index >= goal.
//! 2. For each of them (at most <pairs>): take it apart into P, Q and rows, run the
//!    unrestricted search on this one pair (P, Q) with target = goal, and check that this
//!    very tournament is among the completions found.
#![allow(dead_code)]
mod cube;
mod index;
mod runner;
mod search;
mod tests;
mod tour;
use cube::*;
use std::collections::{BTreeMap, HashMap};
use std::time::Instant;
use tour::*;

/// i(t + v) for all in-sets of a further vertex v
fn all_insertions(t: &Tour) -> Vec<V> {
    let zero = |m: usize| vec![V::all(0); 1usize << (m - 6)];
    let (mut f, mut b) = (zero(6), zero(6));
    let part = |m: usize| -> Vec<u32> { (0..m).map(|v| t.inn[v] & ((1 << m) - 1)).collect() };
    plain_front_back(&part(6), bytes_mut(&mut f), bytes_mut(&mut b));
    for m in 6..t.n {
        let (mut f2, mut b2) = (zero(m + 1), zero(m + 1));
        extend(&part(m), &f, &b, t.inn[m] & ((1 << m) - 1), &mut f2, &mut b2);
        f = f2;
        b = b2;
    }
    let mut d = zero(t.n);
    insertion_costs(t.n, &f, &b, &mut d);
    d
}

/// index by the fast tables
fn fast_index(t: &Tour) -> u8 {
    let last = t.n - 1;
    let vs: Vec<usize> = (0..last).collect();
    bytes(&all_insertions(&t.relabel(&vs)))[t.inn[last] as usize]
}

/// Local search among the tournaments with an automorphism with cycles of length `order`.
fn symmetric(r: &mut tests::Random, n: usize, order: usize, goal: u8, until: impl Fn() -> bool, found: &mut BTreeMap<Tour, u32>, reached: &mut BTreeMap<u8, u64>) -> u64 {
    let mut steps = 0;
    while !until() {
        // number of cycles: as many as possible, or one or two less
        let most = n / order;
        let cycles = most - r.below(most.min(2));
        let next = |v: usize| if v >= cycles * order { v } else if v % order == order - 1 { v + 1 - order } else { v + 1 };
        // orbits of arcs a -> b with a < b at the start
        let mut seen = vec![false; n * n];
        let mut orbits: Vec<Vec<(usize, usize)>> = vec![];
        for a in 0..n {
            for b in a + 1..n {
                let (mut x, mut y) = (a, b);
                let mut o = vec![];
                while !seen[x * n + y] {
                    seen[x * n + y] = true;
                    seen[y * n + x] = true;
                    o.push((x, y));
                    x = next(x);
                    y = next(y);
                }
                if !o.is_empty() {
                    orbits.push(o);
                }
            }
        }
        let turn = |t: &mut Tour, o: &Vec<(usize, usize)>| for &(x, y) in o {
            t.inn[x] ^= 1 << y;
            t.inn[y] ^= 1 << x;
        };
        let mut t = Tour::empty();
        t.n = n;
        for o in &orbits {
            for &(x, y) in o {
                t.inn[y] |= 1 << x;
            }
        }
        for o in &orbits {
            if r.below(2) == 0 {
                turn(&mut t, o);
            }
        }
        assert!(t.is_valid());
        let mut now = fast_index(&t);
        let mut stale = 0;
        while stale < 4 * orbits.len() && !until() {
            let mut t2 = t;
            for _ in 0..1 + r.below(2) {
                turn(&mut t2, &orbits[r.below(orbits.len())]);
            }
            let i = fast_index(&t2);
            steps += 1;
            stale += 1;
            if i > now {
                stale = 0;
            }
            if i >= now {
                now = i;
                t = t2;
            }
            if i >= goal && found.len() < 100000 {
                found.insert(canon(&t2).t, i as u32);
            }
        }
        *reached.entry(now).or_insert(0) += 1;
    }
    steps
}

fn main() {
    let a: Vec<u64> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (n, goal, seconds, seed, pairs) = (a[0] as usize, a[1] as u8, a[2] as f64, a[3], a[4] as usize);
    let q = n / 2;
    let mut r = tests::Random(seed);
    let clock = Instant::now();
    let mut found: BTreeMap<Tour, u32> = BTreeMap::new();
    let mut reached: BTreeMap<u8, u64> = BTreeMap::new();
    let mut steps = 0u64;
    if let Some(&order) = a.get(5) {
        steps = symmetric(&mut r, n, order as usize, goal, || clock.elapsed().as_secs_f64() > seconds, &mut found, &mut reached);
    }
    while clock.elapsed().as_secs_f64() < seconds {
        let mut t = r.tour(n);
        let mut now = 0u8;
        let mut stale = 0;
        while stale < 6 * n && clock.elapsed().as_secs_f64() < seconds {
            let v = r.below(n);
            let others: Vec<usize> = (0..n).filter(|&w| w != v).collect();
            let rest = t.relabel(&others);
            let d = all_insertions(&rest);
            let d = &bytes(&d)[..1 << (n - 1)];
            let top = *d.iter().max().unwrap();
            let number = d.iter().filter(|&&x| x == top).count();
            let pick = r.below(number);
            let s = d.iter().enumerate().filter(|x| *x.1 == top).nth(pick).unwrap().0;
            t = rest.add_vertex(s as u32);
            steps += 1;
            if top > now {
                now = top;
                stale = 0;
            } else {
                stale += 1;
            }
            if top >= goal && found.len() < 100000 {
                found.insert(canon(&t).t, top as u32);
            }
        }
        *reached.entry(now).or_insert(0) += 1;
    }
    println!("n={}: {} steps, {} starts, best index reached by start {:?}", n, steps, reached.values().sum::<u64>(), reached);
    println!("{} classes with index at least {}", found.len(), goal);
    if pairs == 0 || found.is_empty() {
        return;
    }
    let p = search::Problem::new(q, goal as i32);
    let place: HashMap<Tour, usize> = p.halves.iter().enumerate().map(|(i, x)| (x.t, i)).collect();
    let mut w = search::Worker::new(&p);
    let mut list: Vec<Tour> = found.keys().copied().collect();
    while list.len() > pairs {
        let i = r.below(list.len());
        list.swap_remove(i);
    }
    for t in &list {
        let i = index::index(t);
        assert!(i >= goal as u32 && i == index::index_by_search(t));
        let pl = tests::Planted::new(&mut r, t, &place, q);
        let spare = p.halves[pl.p].index + p.halves[pl.qn].index - p.base;
        assert!(spare >= 0);
        let t0 = Instant::now();
        w.prepare_q(pl.qn);
        w.run_pair(pl.p, spare);
        let c = std::mem::take(&mut w.count);
        assert!(c.found.contains(&pl.t), "a tournament was missed: {}", t.text());
        println!(
            "{} index {}: found again among {} completions of its pair (i(P), i(Q)) = ({}, {}), {} partial tournaments, {:.1} s",
            t.text(), i, c.found.len(), p.halves[pl.p].index, p.halves[pl.qn].index, c.partial.iter().sum::<u64>(), t0.elapsed().as_secs_f64()
        );
    }
}
