// SPDX-License-Identifier: Apache-2.0
//! Tests. Every one of them panics when something does not agree.

use crate::cube::*;
use crate::index::*;
use crate::runner::run_all;
use crate::search::*;
use crate::tour::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::BufRead;

pub struct Random(pub u64);
impl Random {
    pub fn next(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
        z ^ z >> 31
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn tour(&mut self, n: usize) -> Tour {
        let mut t = Tour::empty();
        for v in 0..n {
            t = t.add_vertex(self.next() as u32 & ((1 << v) - 1));
        }
        t
    }
    pub fn shuffle(&mut self, v: &mut [usize]) {
        for i in (1..v.len()).rev() {
            v.swap(i, self.below(i + 1));
        }
    }
}

fn tour_number(n: usize, code: u32) -> Tour {
    let mut t = Tour::empty();
    let mut c = code;
    for v in 0..n {
        t = t.add_vertex(c & ((1 << v) - 1));
        c >>= v;
    }
    t
}

/// front and back tables of t by the fast kernel (n >= 6: the first six vertices plainly)
fn fast_tables(t: &Tour) -> (Vec<V>, Vec<V>) {
    let zero = |m: usize| vec![V::all(0); 1usize << (m.max(6) - 6)];
    let m0 = t.n.min(6);
    let (mut f, mut b) = (zero(m0), zero(m0));
    let start: Vec<u32> = (0..m0).map(|v| t.inn[v] & ((1 << m0) - 1)).collect();
    plain_front_back(&start, bytes_mut(&mut f), bytes_mut(&mut b));
    for m in 6..t.n {
        let inn: Vec<u32> = (0..m).map(|v| t.inn[v] & ((1 << m) - 1)).collect();
        let (mut f2, mut b2) = (zero(m + 1), zero(m + 1));
        extend(&inn, &f, &b, t.inn[m] & ((1 << m) - 1), &mut f2, &mut b2);
        f = f2;
        b = b2;
    }
    (f, b)
}

/// The routines for the index against each other: all labelled tournaments with up to six vertices, random larger ones.
pub fn index_routines() {
    let mut max = vec![];
    for n in 1..=6usize {
        let all = 1u32 << (n * (n - 1) / 2);
        let mut top = 0;
        for code in 0..all {
            let t = tour_number(n, code);
            assert!(t.is_valid());
            let i = index_by_orders(&t);
            assert_eq!(i, index(&t));
            assert_eq!(i, index_by_search(&t));
            let (f, b) = fast_tables(&t);
            assert_eq!(i as u8, bytes(&f)[(1 << n) - 1]);
            assert_eq!(i as u8, bytes(&b)[0]);
            top = top.max(i);
        }
        max.push(top);
        println!("n={}: all {} labelled tournaments, all {} routines agree, largest index {}", n, all, 5, top);
    }
    assert_eq!(max, [0, 0, 1, 1, 3, 4]);
    let mut r = Random(1);
    for (n, number) in [(7usize, 20000usize), (8, 3000)] {
        for _ in 0..number {
            let t = r.tour(n);
            let i = index_by_orders(&t);
            assert_eq!(i, index(&t));
            assert_eq!(i, index_by_search(&t));
            let (f, b) = fast_tables(&t);
            assert_eq!(i as u8, bytes(&f)[(1 << n) - 1]);
            assert_eq!(i as u8, bytes(&b)[0]);
        }
        println!("n={}: {} random tournaments, all routines agree", n, number);
    }
}

/// Tournaments in the format of gentourng (upper triangle, row by row; 1 = the smaller vertex beats the larger).
fn read_upper(n: usize, l: &str) -> Tour {
    let b = l.as_bytes();
    assert_eq!(b.len(), n * (n - 1) / 2);
    let mut t = Tour::empty();
    t.n = n;
    let mut k = 0;
    for i in 0..n {
        for j in i + 1..n {
            if b[k] == b'1' {
                t.inn[j] |= 1 << i;
            } else {
                t.inn[i] |= 1 << j;
            }
            k += 1;
        }
    }
    t
}

/// The own lists of types against the lists of another program (one file per n).
pub fn lists(dir: &str) {
    let number = [1usize, 1, 1, 2, 4, 12, 56, 456, 6880, 191536];
    for n in 1..=9usize {
        let l = types(n);
        assert_eq!(l.len(), number[n]);
        assert!(mass_is_right(n, &l));
        let mine: BTreeSet<Tour> = l.iter().map(|x| x.0).collect();
        assert_eq!(mine.len(), l.len());
        let mut hist = BTreeMap::new();
        for t in &mine {
            assert!(t.is_valid());
            *hist.entry(index(t)).or_insert(0) += 1;
        }
        let mut compared = "";
        if n >= 2 {
            let text = std::fs::read_to_string(format!("{}/t{}.txt", dir, n)).unwrap();
            let other: BTreeSet<Tour> = text.lines().map(|l| canon(&read_upper(n, l)).t).collect();
            assert_eq!(text.lines().count(), l.len());
            assert!(mine == other);
            compared = ", same types as in the list of gentourng";
        }
        println!("n={}: {} types, sum of n!/|Aut| = 2^{}{}; number by index {:?}", n, l.len(), n * (n - 1) / 2, compared, hist);
    }
}

/// Number of completions that a complete search must list for the class of t:
/// (1/|Aut t|) * sum of |Aut t[P]| |Aut t[Q]| over all sets P of q low vertices.
pub fn expected_completions(t: &Tour) -> u64 {
    let q = t.n / 2;
    let low: u32 = (0..t.n).filter(|&v| t.loss(v) <= q - 1).map(|v| 1u32 << v).sum();
    let all = (1u32 << t.n) - 1;
    let mut sum = 0;
    for p in 0..=all {
        if p & !low == 0 && p.count_ones() as usize == q {
            sum += canon(&t.induced(p)).aut * canon(&t.induced(all & !p)).aut;
        }
    }
    let a = canon(t).aut;
    assert_eq!(sum % a, 0);
    sum / a
}

pub struct Classes {
    /// class -> number of completions found
    pub found: BTreeMap<Tour, u64>,
    /// classes found together with their reversals
    pub both: BTreeSet<Tour>,
}

/// Checks every completion by the two separate index routines, sorts them into classes and
/// compares the number of completions of every class with the predicted one.
pub fn classes(list: &[Tour], q: usize, target: i32) -> Classes {
    let mut found: BTreeMap<Tour, u64> = BTreeMap::new();
    let mut both = BTreeSet::new();
    for t in list {
        assert!(t.is_valid() && t.n == 2 * q);
        for v in q..2 * q {
            assert!(t.loss(v) <= q - 1, "a vertex of P has too many losses");
        }
        *found.entry(canon(t).t).or_insert(0) += 1;
    }
    for (t, number) in &found {
        let i = index(t);
        assert!(i as i32 >= target && i == index_by_search(t));
        assert_eq!(*number, expected_completions(t), "wrong number of completions for {}", t.text());
        both.insert(*t);
        both.insert(canon(&t.reversed()).t);
    }
    // the reversal of a found class is found too if it has q low vertices
    for t in &both {
        assert_eq!(found.contains_key(t), expected_completions(t) > 0);
    }
    Classes { found, both }
}

fn one_target(p: &Problem, target: i32) -> (Counts, Classes) {
    let pr = p.with_target(target);
    let c = run_all(&pr, 4);
    assert_eq!(c.pairs, pr.number_of_pairs());
    let k = classes(&c.found, p.q, target);
    println!(
        "n={} target {}: {} pairs, {} partial tournaments, {} completions in {} classes, with reversals {} classes",
        2 * p.q, target, c.pairs, c.partial.iter().sum::<u64>(), c.found.len(), k.found.len(), k.both.len()
    );
    (c, k)
}

/// The search for small n: comparison with the complete lists for n = 6 and 8, and the largest index and the number of
/// tournaments that reach it for n = 6, 8, 10, 12 (from the literature) and 14 (from the main program).
pub fn small_cases() {
    // complete lists: the search must find exactly the classes with large index
    for q in [3usize, 4] {
        let p = Problem::new(q, 0);
        let all: Vec<(Tour, u32)> = types(2 * q).iter().map(|(t, _)| (*t, index(t))).collect();
        let top = all.iter().map(|x| x.1).max().unwrap() as i32;
        for target in (1..=top + 1).rev() {
            let (_, k) = one_target(&p, target);
            let want: BTreeSet<Tour> = all.iter().filter(|x| x.1 as i32 >= target).map(|x| x.0).collect();
            assert!(k.both == want);
            println!("   the complete list of types on {} vertices has the same {} classes", 2 * q, want.len());
        }
    }
    let known = [(3usize, 4, 4), (4, 8, 66), (5, 15, 1), (6, 22, 10), (7, 31, 56)];
    for (q, best, number) in known {
        let p = Problem::new(q, 0);
        let (_, k) = one_target(&p, best);
        assert!(!k.both.is_empty());
        for t in &k.both {
            println!("   {} index {} group {} losses {:?}", t.text(), index(t), canon(t).aut, {
                let mut l: Vec<usize> = (0..t.n).map(|v| t.loss(v)).collect();
                l.sort();
                l
            });
        }
        println!("   classes: {} (expected {})", k.both.len(), number);
        assert_eq!(k.both.len(), number);
        let (c, _) = one_target(&p, best + 1);
        assert!(c.found.is_empty());
    }
}

/// n = 10: all types from gentourng on standard input, compared with the search for three targets.
pub fn ten() {
    let mut want: BTreeMap<Tour, u32> = BTreeMap::new();
    let mut number = 0u64;
    let mut hist = BTreeMap::new();
    let input = std::io::stdin().lock();
    for l in input.lines() {
        let t = read_upper(10, &l.unwrap());
        number += 1;
        let i = index(&t);
        *hist.entry(i).or_insert(0u64) += 1;
        if i >= 13 {
            assert!(want.insert(canon(&t).t, i).is_none());
        }
    }
    println!("n=10: {} types read, by index {:?}", number, hist);
    assert_eq!(number, 9733056);
    let p = Problem::new(5, 0);
    for target in [15, 14, 13] {
        let (_, k) = one_target(&p, target);
        let w: BTreeSet<Tour> = want.iter().filter(|x| *x.1 as i32 >= target).map(|x| *x.0).collect();
        assert!(k.both == w);
        println!("   same {} classes as in the complete list", w.len());
    }
}

/// Raise the index of a random tournament by random changes of single arcs.
pub fn climb(r: &mut Random, n: usize, steps: usize) -> (Tour, u32) {
    let mut t = r.tour(n);
    let mut i = index(&t);
    for _ in 0..steps {
        let mut t2 = t;
        for _ in 0..1 + r.below(2) {
            let a = r.below(n);
            let b = (a + 1 + r.below(n - 1)) % n;
            t2.inn[a] ^= 1 << b;
            t2.inn[b] ^= 1 << a;
        }
        let j = index(&t2);
        if j >= i {
            t = t2;
            i = j;
        }
    }
    (t, i)
}

/// The tables of cube.rs against the plain tables.
pub fn kernel(reps: usize) {
    let mut r = Random(2);
    for m in 6..=17usize {
        let number = if m <= 12 { reps } else { (reps / 20).max(4) };
        for k in 0..number {
            // random ones, and extreme ones: X = A + B, A loses to B, almost transitive inside
            let mut t = r.tour(m);
            if k % 4 == 0 {
                let a = r.below(m + 1);
                let mut x = Tour::empty();
                for v in 0..m {
                    let noise = if k % 8 == 0 { 0 } else { (r.next() & r.next() & r.next()) as u32 };
                    let s = if v < a { 0 } else { (1u32 << a) - 1 } ^ noise;
                    x = x.add_vertex(s & ((1 << v) - 1));
                }
                t = if k % 16 < 8 { x } else { x.reversed() };
            }
            let row = match k % 5 { 0 => 0, 1 => (1u32 << m) - 1, _ => r.next() as u32 & ((1 << m) - 1) };
            let zero = |m: usize| vec![V::all(0); 1usize << (m - 6)];
            let (mut f, mut b) = (zero(m), zero(m));
            plain_front_back(&t.inn[..m], bytes_mut(&mut f), bytes_mut(&mut b));
            let (mut f2, mut b2, mut d2) = (zero(m + 1), zero(m + 1), zero(m + 1));
            extend(&t.inn[..m], &f, &b, row, &mut f2, &mut b2);
            insertion_costs(m + 1, &f2, &b2, &mut d2);
            let t2 = t.add_vertex(row);
            let (mut f3, mut b3, mut d3) = (zero(m + 1), zero(m + 1), zero(m + 1));
            plain_front_back(&t2.inn[..m + 1], bytes_mut(&mut f3), bytes_mut(&mut b3));
            plain_insertion_costs(m + 1, bytes(&f3), bytes(&b3), bytes_mut(&mut d3));
            assert!(bytes(&f2) == bytes(&f3) && bytes(&b2) == bytes(&b3) && bytes(&d2) == bytes(&d3));
            // same-gap bounds: equal to the plain ones, and never below the exact index
            let (mut g2, mut g3) = (zero(m), zero(m));
            same_gap_costs(m, &f, &b, row, &mut g2);
            plain_same_gap_costs(m, bytes(&f), bytes(&b), row, bytes_mut(&mut g3));
            assert!(bytes(&g2) == bytes(&g3));
            for s in 0..1usize << m {
                for arc in 0..2 {
                    assert!(bytes(&g2)[s] >= bytes(&d2)[s | arc << m]);
                }
            }
            // some entries against an exact index of the larger tournament
            if m <= 11 {
                let t3 = index_table(&t2);
                assert_eq!(bytes(&f2)[(2 << m) - 1], t3[(2 << m) - 1]);
                for _ in 0..3 {
                    let s = r.below(2 << m);
                    assert_eq!(bytes(&d2)[s] as u32, index(&t2.add_vertex(s as u32)));
                    let a = r.below(2 << m);
                    let rest = (2 << m) - 1 & !a;
                    // front: first A in best order, then the arcs from the rest into A; back: the rest
                    let into: u32 = (0..=m).filter(|v| a >> v & 1 == 1).map(|v| (t2.inn[v] & rest as u32).count_ones()).sum();
                    assert_eq!(bytes(&f2)[a] as u32, t3[a] as u32 + into);
                    assert_eq!(bytes(&b2)[a], t3[rest]);
                }
            }
        }
        println!("kernel, {} -> {} vertices: {} tournaments, all tables equal to the plain ones", m, m + 1, number);
    }
}

/// Inequality (N) and the function need() on random tournaments with random low sets P, all
/// subsets U; i(R), i(Q u U), i(T) by exact computation.
pub fn inequality(q: usize, number: usize) {
    let mut r = Random(3 + q as u64);
    let p = Problem::new(q, 0);
    let place: HashMap<Tour, usize> = p.halves.iter().enumerate().map(|(i, x)| (x.t, i)).collect();
    let n = 2 * q;
    let (mut equal, mut tested) = (0u64, 0u64);
    for k in 0..number {
        let t = if k % 2 == 0 { r.tour(n) } else { climb(&mut r, n, if n <= 14 { 60 } else { 15 }).0 };
        let pl = Planted::new(&mut r, &t, &place, q);
        let table = index_table(&pl.t);
        let i_t = table[(1 << n) - 1] as i32;
        let pr = p.with_target(i_t);
        let mut w = Worker::new(&pr);
        let e = pl.gaps();
        w.set_low(pl.p, e);
        let pq = (1usize << q) - 1;
        for u in 0..1usize << q {
            let i_qu = table[pq | u << q] as i32;
            // exact value of the order "R first, then Q u U"
            let rest = pq & !u;
            let k = rest.count_ones() as i32;
            let losses: i32 = (0..q).filter(|v| rest >> v & 1 == 1).map(|v| pl.t.loss(q + v) as i32).sum();
            let order = i_qu + table[rest << q] as i32 + losses - k * (k - 1) / 2;
            assert!(i_t <= order);
            // the weaker form with h instead of the losses
            assert!(i_t <= i_qu + table[rest << q] as i32 + (q as i32 - 1) * k - k * (k - 1) / 2);
            // need() is exactly the value that makes this an inequality for i(Q u U)
            assert_eq!(w.need(u), i_t - (order - i_qu));
            assert!(i_qu >= w.need(u));
            equal += (i_qu == w.need(u)) as u64;
            tested += 1;
        }
    }
    println!("q={}: {} tournaments, {} subsets U: (N) holds, need() exact; equality in {} cases", q, number, tested, equal);
}

/// A tournament t on 2q vertices rewritten as Q-type + P-type + rows.
pub struct Planted {
    /// relabelled: vertices 0..q are the representative of Q, q..2q that of P
    pub t: Tour,
    pub q: usize,
    pub p: usize,
    pub qn: usize,
}
impl Planted {
    pub fn new(r: &mut Random, t: &Tour, place: &HashMap<Tour, usize>, q: usize) -> Planted {
        let n = 2 * q;
        let mut t = *t;
        let lows = |t: &Tour| -> Vec<usize> { (0..n).filter(|&v| t.loss(v) <= q - 1).collect() };
        if lows(&t).len() < q {
            t = t.reversed();
        }
        let mut low = lows(&t);
        assert!(low.len() >= q);
        r.shuffle(&mut low);
        let ps = &low[..q];
        let qs: Vec<usize> = (0..n).filter(|v| !ps.contains(v)).collect();
        let (cp, cq) = (canon(&t.relabel(ps)), canon(&t.relabel(&qs)));
        let mut order: Vec<usize> = cq.order[..q].iter().map(|&i| qs[i]).collect();
        order.extend(cp.order[..q].iter().map(|&i| ps[i]));
        Planted { t: t.relabel(&order), q, p: place[&cp.t], qn: place[&cq.t] }
    }
    pub fn row(&self, v: usize) -> usize {
        self.t.inn[self.q + v] as usize & ((1 << self.q) - 1)
    }
    pub fn gaps(&self) -> [i32; 9] {
        let mut e = [0; 9];
        for v in 0..self.q {
            e[v] = self.q as i32 - 1 - self.t.loss(self.q + v) as i32;
        }
        e
    }
}

/// Planted tournaments: T is taken apart into P, Q and rows, the target is
/// set to i(T), and the search is run on this pair with only the rows of T and some random
/// further rows allowed. It must find T; with target i(T) + 1 it must not find T.
/// Also, for the same Q, the tables for one and two vertices against exact indices.
pub fn planted(q: usize, number: usize, steps: usize) {
    let mut r = Random(100 + q as u64);
    let p = Problem::new(q, 0);
    let place: HashMap<Tour, usize> = p.halves.iter().enumerate().map(|(i, x)| (x.t, i)).collect();
    let n = 2 * q;
    let mut hist = BTreeMap::new();
    let mut others = 0;
    for k in 0..number {
        let changes = if k % 4 == 0 { 0 } else { r.below(steps + 1) };
        let (t, i_t) = climb(&mut r, n, changes);
        *hist.entry(i_t).or_insert(0) += 1;
        let pl = Planted::new(&mut r, &t, &place, q);
        for more in 0..2 {
            let pr = p.with_target(i_t as i32 + more);
            let mut w = Worker::new(&pr);
            w.prepare_q(pl.qn);
            for v in 0..q {
                let mut a = Rows::NONE;
                a.insert(pl.row(v));
                for _ in 0..r.below(4) {
                    a.insert(r.below(1 << q));
                }
                w.allow[v] = a;
            }
            let spare = pr.halves[pl.p].index + pr.halves[pl.qn].index - pr.base;
            if spare >= 0 {
                w.run_pair(pl.p, spare);
            }
            assert!(w.count.found.iter().all(|x| index(x) as i32 >= pr.t));
            assert_eq!(w.count.found.contains(&pl.t), more == 0, "planted tournament {}", t.text());
            others += w.count.found.len() - (1 - more as usize);
            // tables for one and two vertices
            if more == 0 {
                let qt = pr.halves[pl.qn].t;
                for _ in 0..20 {
                    let (s, s2, o) = (r.below(1 << q), r.below(1 << q), r.below(2));
                    let one = qt.add_vertex(s as u32);
                    let two = one.add_vertex((s2 | o << q) as u32);
                    if let Some((a, b)) = w.table_entries(s, s2, o) {
                        assert_eq!(a, index(&one));
                        assert_eq!(b, index(&two));
                    }
                }
            }
        }
    }
    println!("q={}: {} planted tournaments found with target i(T) and not with i(T)+1 (other completions met: {}); by index {:?}", q, number, others, hist);
}

/// Only in the checking build: the search itself on random pairs of halves, the
/// decision at every `every`-th partial tournament repeated with exact computations.
#[cfg(debug_assertions)]
pub fn audited(q: usize, target: i32, number_q: usize, number_p: usize, every: u64) {
    let mut r = Random(500 + q as u64 + target as u64);
    let p = Problem::new(q, target);
    let mut w = Worker::new(&p);
    w.audit_every = every;
    for _ in 0..number_q {
        // an index for Q first, so that rare indices occur too
        let number = p.number_of_q();
        let i = p.halves[r.below(number)].index;
        let i = if r.below(2) == 0 { i } else { p.halves[0].index - r.below((p.halves[0].index - i + 1) as usize) as i32 };
        let same: Vec<usize> = (0..number).filter(|&j| p.halves[j].index == i).collect();
        let qn = same[r.below(same.len())];
        w.prepare_q(qn);
        let ps = p.halves.iter().take_while(|x| x.index + i >= p.base).count();
        for _ in 0..number_p {
            let j = r.below(ps);
            w.run_pair(j, p.halves[j].index + i - p.base);
        }
    }
    println!(
        "n={} target {}: {} pairs, {} partial tournaments; decisions repeated exactly: {} at the start, {:?} later, all equal",
        2 * q, target, w.count.pairs, w.count.partial.iter().sum::<u64>(), w.audited_first, w.audited
    );
}
#[cfg(not(debug_assertions))]
pub fn audited(_: usize, _: i32, _: usize, _: usize, _: u64) {
    panic!("this test needs the checking build slater2-check");
}
