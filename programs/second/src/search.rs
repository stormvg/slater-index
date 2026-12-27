// SPDX-License-Identifier: Apache-2.0
//! The search over all pairs of halves.
//!
//! n = 2q, h = q - 1, target t. T or its reverse, which has the same index, has a set P of
//! q vertices with at most h losses each; Q is the set of the other q vertices. For v in P write
//!   loss(v) = h - e(v),   e(v) >= 0 the "gap" of v.
//! For U a subset of P, R = P \ U and k = |R| (R first, then a best order of Q u U):
//!   i(T) <= i(Q u U) + i(R) + sum of loss(v) over R - k(k-1)/2,
//! so i(T) >= t forces
//!   i(Q u U) >= need(U) := t + k(k-1)/2 - h k + e(R) - i(R).                    (N)
//! With U = {} this reads: total gap e(P) <= i(P) + i(Q) - (t - q(q-1)/2).
//!
//! For every ordered pair (P, Q) of types and every gap vector e that satisfies the last
//! inequality, the unknown arcs form one "row" per vertex v of P: the set S_v of the
//! vertices of Q that beat v. Its size is known, |S_v| = h - e(v) - loss of v inside P.
//! The rows are the variables of a constraint problem; the possible rows of v form a set
//! of subsets of Q, stored as a bit set ("Rows"). Constraints used:
//!   (1) (N) for U = {v}: a condition on S_v alone;
//!   (2) (N) for U = {v, w}: a condition on S_v and S_w, read from a table made once for
//!       each Q and used for all P;
//!   (3) (N) for U = W + y, where W is the set of the vertices of P placed so far and y
//!       any vertex not yet placed: all rows of y are tested at once with formula (*) of
//!       cube.rs. Before that, (3') tests upper bounds for i(Q u U) that cost much less;
//!       they save time but never change the outcome.
//! The next vertex to be placed is always one with the fewest possible rows left. When
//! a single vertex is left, (3) with U = P says i(T) >= t, so its remaining rows are
//! exactly the solutions.

use crate::cube::*;
use crate::index;
use crate::tour::*;
use std::sync::Arc;

/// A set of subsets of Q: bit S is set if the subset S is a member.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(C, align(64))]
pub struct Rows(pub [u64; 8]);

impl Rows {
    pub const NONE: Rows = Rows([0; 8]);
    pub const ALL: Rows = Rows([!0; 8]);
    #[inline(always)]
    pub fn and(&self, o: &Rows) -> Rows {
        let mut r = *self;
        for i in 0..8 {
            r.0[i] &= o.0[i];
        }
        r
    }
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.0.iter().fold(0, |a, b| a | b) == 0
    }
    #[inline(always)]
    pub fn len(&self) -> u32 {
        self.0.iter().map(|x| x.count_ones()).sum()
    }
    pub fn insert(&mut self, s: usize) {
        self.0[s >> 6] |= 1 << (s & 63);
    }
    pub fn has(&self, s: usize) -> bool {
        self.0[s >> 6] >> (s & 63) & 1 == 1
    }
    #[inline(always)]
    pub fn for_each(&self, mut f: impl FnMut(usize)) {
        for i in 0..8 {
            let mut x = self.0[i];
            while x != 0 {
                f(i << 6 | x.trailing_zeros() as usize);
                x &= x - 1;
            }
        }
    }
}

/// An isomorphism type on q vertices, used both as P and as Q.
pub struct Half {
    pub t: Tour,
    pub index: i32,
}

pub struct Problem {
    pub q: usize,
    pub t: i32,
    /// t - q(q-1)/2: least value of i(P) + i(Q)
    pub base: i32,
    /// all types, largest index first
    pub halves: Arc<Vec<Half>>,
    /// i(T[M]) for type number j and vertex set M at position j * 2^q + M
    pub sub: Arc<Vec<u8>>,
    /// largest index on q - 1 vertices
    pub top_less: i32,
}

impl Problem {
    pub fn new(q: usize, t: i32) -> Problem {
        let list = types(q);
        assert!(mass_is_right(q, &list), "the list of types is not complete");
        let mut all: Vec<(Vec<u8>, Tour)> = list.iter().map(|(t, _)| (index::index_table(t), *t)).collect();
        let full = (1usize << q) - 1;
        all.sort_by(|a, b| (b.0[full], a.1).cmp(&(a.0[full], b.1)));
        let mut halves = vec![];
        let mut sub = vec![];
        let mut top_less = 0;
        for (s, t) in all {
            for v in 0..q {
                top_less = top_less.max(s[full & !(1 << v)] as i32);
            }
            halves.push(Half { t, index: s[full] as i32 });
            sub.extend(s);
        }
        let base = t - (q * (q - 1) / 2) as i32;
        Problem { q, t, base, halves: Arc::new(halves), sub: Arc::new(sub), top_less }
    }
    /// The same lists with another target.
    pub fn with_target(&self, t: i32) -> Problem {
        let base = t - (self.q * (self.q - 1) / 2) as i32;
        Problem { q: self.q, t, base, halves: self.halves.clone(), sub: self.sub.clone(), top_less: self.top_less }
    }
    /// Number of types that can occur as Q (they come first in the list).
    pub fn number_of_q(&self) -> usize {
        self.halves.iter().filter(|x| x.index + self.halves[0].index >= self.base).count()
    }
    /// Number of admissible pairs, from the numbers of types of each index.
    pub fn number_of_pairs(&self) -> u64 {
        let mut hist = [0u64; 64];
        for x in self.halves.iter() {
            hist[x.index as usize] += 1;
        }
        let mut n = 0;
        for a in 0..64 {
            for b in 0..64 {
                if (a + b) as i32 >= self.base {
                    n += hist[a] * hist[b];
                }
            }
        }
        n
    }
}

#[derive(Default, Clone, Debug, PartialEq)]
pub struct Counts {
    pub pairs: u64,
    /// pairs with a gap vector
    pub vectors: u64,
    /// those in which every vertex of P has a possible row by itself
    pub started: u64,
    /// rows tried for the d-th placed vertex
    pub rows: [u64; 10],
    /// partial tournaments built and tested on q + d + 1 vertices (after the test with pairs)
    pub partial: [u64; 10],
    /// those that passed all tests
    pub good: [u64; 10],
    pub found: Vec<Tour>,
}

impl Counts {
    pub fn add(&mut self, o: Counts) {
        self.pairs += o.pairs;
        self.vectors += o.vectors;
        self.started += o.started;
        for i in 0..10 {
            self.rows[i] += o.rows[i];
            self.partial[i] += o.partial[i];
            self.good[i] += o.good[i];
        }
        self.found.extend(o.found);
    }
}

/// Tables are kept for the values 0..CAP of need(). An index on at most q + 2 = 11
/// vertices is at most 55/2 (take an order or its reverse), so a larger need() leaves
/// no row at all.
const CAP: usize = 28;

pub struct Worker<'a> {
    pr: &'a Problem,
    pub count: Counts,
    // ---- depends on Q only
    q_tour: Tour,
    /// level[size][x]: rows S with |S| = size and i(Q + v) >= x
    level: Vec<[Rows; CAP]>,
    /// pairs[x][o * 2^q + S]: rows of y with i(Q + v + y) >= x when v has row S; o = 1 if v beats y
    pairs: Vec<Vec<Rows>>,
    /// the rows S of v that can occur; pairs, front1 and back1 are made for these only
    kept: Rows,
    /// tables of Q + v for every row S of v that can occur
    front1: Vec<V>,
    back1: Vec<V>,
    // ---- depends on P and e
    p_tour: Tour,
    p_number: usize,
    e: [i32; 9],
    // ---- current branch: tables of Q u W for |W| = d
    front: Vec<Vec<V>>,
    back: Vec<Vec<V>>,
    cost: Vec<V>,
    x_tour: [Tour; 10],
    placed: [usize; 10],
    /// rows allowed from outside for every vertex of P: all of them, except in tests
    pub allow: [Rows; 9],
    #[cfg(debug_assertions)]
    pub audit_every: u64,
    #[cfg(debug_assertions)]
    calls: u64,
    #[cfg(debug_assertions)]
    starts: u64,
    #[cfg(debug_assertions)]
    pub audited: [u64; 9],
    #[cfg(debug_assertions)]
    pub audited_first: u64,
}

fn blocks(m: usize) -> usize {
    1 << (m.max(6) - 6)
}

impl<'a> Worker<'a> {
    pub fn new(pr: &'a Problem) -> Worker<'a> {
        let q = pr.q;
        assert!((3..=9).contains(&q));
        Worker {
            pr,
            count: Counts::default(),
            q_tour: Tour::empty(),
            level: vec![[Rows::NONE; CAP]; q + 1],
            pairs: vec![vec![Rows::NONE; 2 << q]; CAP],
            kept: Rows::NONE,
            front1: vec![V::all(0); blocks(q + 1) << q],
            back1: vec![V::all(0); blocks(q + 1) << q],
            p_tour: Tour::empty(),
            p_number: 0,
            e: [0; 9],
            front: (0..=q).map(|d| vec![V::all(0); blocks(q + d)]).collect(),
            back: (0..=q).map(|d| vec![V::all(0); blocks(q + d)]).collect(),
            cost: vec![V::all(0); blocks(2 * q)],
            x_tour: [Tour::empty(); 10],
            placed: [0; 10],
            allow: [Rows::ALL; 9],
            #[cfg(debug_assertions)]
            audit_every: 0,
            #[cfg(debug_assertions)]
            calls: 0,
            #[cfg(debug_assertions)]
            starts: 0,
            #[cfg(debug_assertions)]
            audited: [0; 9],
            #[cfg(debug_assertions)]
            audited_first: 0,
        }
    }

    /// Everything for one Q: all admissible P (they come first in the list).
    pub fn run_q(&mut self, number: usize) {
        let pr = self.pr;
        self.prepare_q(number);
        for j in 0..pr.halves.len() {
            let spare = pr.halves[j].index + pr.halves[number].index - pr.base;
            if spare < 0 {
                break;
            }
            self.run_pair(j, spare);
        }
    }

    /// All gap vectors with sum at most `spare` = i(P) + i(Q) - base, for the P with number j.
    pub fn run_pair(&mut self, j: usize, spare: i32) {
        self.count.pairs += 1;
        self.set_low(j, [0; 9]);
        self.gaps(0, spare);
    }

    pub fn set_low(&mut self, j: usize, e: [i32; 9]) {
        self.p_tour = self.pr.halves[j].t;
        self.p_number = j;
        self.e = e;
    }

    /// For the tests: i(Q + v) and i(Q + v + y) as they can be read from the tables, for
    /// rows s of v and s2 of y, o = 1 if v beats y. None if no table is kept for s.
    pub fn table_entries(&self, s: usize, s2: usize, o: usize) -> Option<(u32, u32)> {
        let q = self.pr.q;
        let one = (0..CAP).rev().find(|&x| self.level[s.count_ones() as usize][x].has(s))?;
        if !self.kept.has(s) {
            return None;
        }
        let two = (0..CAP).rev().find(|&x| self.pairs[x][o << q | s].has(s2))?;
        Some((one as u32, two as u32))
    }

    /// Tables that depend on Q alone.
    pub fn prepare_q(&mut self, number: usize) {
        let q = self.pr.q;
        let all = 1usize << q;
        let t = self.pr.halves[number].t;
        self.q_tour = t;
        self.x_tour[0] = t;
        plain_front_back(&t.inn[..q], bytes_mut(&mut self.front[0]), bytes_mut(&mut self.back[0]));
        let mut one = vec![0u8; all];
        plain_insertion_costs(q, bytes(&self.front[0]), bytes(&self.back[0]), &mut one);
        for l in self.level.iter_mut() {
            *l = [Rows::NONE; CAP];
        }
        for s in 0..all {
            for x in 0..=(one[s] as usize).min(CAP - 1) {
                self.level[s.count_ones() as usize][x].insert(s);
            }
        }
        // need({v}) >= base - i(P - v) >= least for every P; other rows never occur
        let least = self.pr.base - self.pr.top_less;
        let b1 = blocks(q + 1);
        self.kept = Rows::NONE;
        for s in 0..all {
            if s.count_ones() as usize >= q || (one[s] as i32) < least {
                continue; // never a possible row
            }
            self.kept.insert(s);
            let x = self.x_tour[0].add_vertex(s as u32);
            let (f, b) = (&mut self.front1[s * b1..(s + 1) * b1], &mut self.back1[s * b1..(s + 1) * b1]);
            tables_of(&x, &self.front[0], &self.back[0], f, b);
            costs_of(q + 1, f, b, &mut self.cost);
            let d = bytes(&self.cost);
            for o in 0..2 {
                for x in 0..CAP {
                    self.pairs[x][o << q | s] = Rows(at_least(&d[o << q..(o + 1) << q], x as u8));
                }
            }
        }
    }

    fn gaps(&mut self, v: usize, spare: i32) {
        let q = self.pr.q;
        if v == q {
            self.start();
            return;
        }
        let cap = (q as i32 - 1 - self.p_tour.loss(v) as i32).min(spare);
        for x in 0..=cap {
            self.e[v] = x;
            self.gaps(v + 1, spare - x);
        }
        self.e[v] = 0;
    }

    /// need(U) of (N); u = U as a bit mask.
    #[inline(always)]
    pub fn need(&self, u: usize) -> i32 {
        let q = self.pr.q;
        let r = ((1usize << q) - 1) & !u;
        let k = r.count_ones() as i32;
        let mut e = 0;
        for v in 0..q {
            if r >> v & 1 == 1 {
                e += self.e[v];
            }
        }
        self.pr.t + k * (k - 1) / 2 - (q as i32 - 1) * k + e - self.pr.sub[self.p_number << q | r] as i32
    }

    fn start(&mut self) {
        self.count.vectors += 1;
        let dom = self.first_rows();
        #[cfg(debug_assertions)]
        self.audit_first(&dom);
        if let Some(dom) = dom {
            self.count.started += 1;
            self.place(0, (1 << self.pr.q) - 1, &dom);
        }
    }

    /// The rows of the right size that satisfy (1), or None if some vertex has none.
    fn first_rows(&self) -> Option<[Rows; 9]> {
        let q = self.pr.q;
        let mut dom = [Rows::NONE; 9];
        for v in 0..q {
            let size = q - 1 - self.p_tour.loss(v) - self.e[v] as usize;
            let need = self.need(1 << v).max(0) as usize;
            if need >= CAP {
                return None;
            }
            dom[v] = self.level[size][need].and(&self.allow[v]);
            if dom[v].is_empty() {
                return None;
            }
        }
        Some(dom)
    }

    /// Rows of y that satisfy (2) with v placed in row s.
    #[inline(always)]
    fn partners(&self, v: usize, s: usize, y: usize) -> &Rows {
        let q = self.pr.q;
        let need = self.need(1 << v | 1 << y).max(0) as usize;
        let v_beats_y = (self.p_tour.inn[y] >> v & 1) as usize;
        if need >= CAP {
            return &Rows::NONE;
        }
        debug_assert!(self.kept.has(s));
        &self.pairs[need][v_beats_y << q | s]
    }

    /// W = placed[0..d] has its rows; dom[y] = rows still possible for y in rest = P \ W.
    fn place(&mut self, d: usize, rest: usize, dom: &[Rows; 9]) {
        let q = self.pr.q;
        // the vertex with the fewest rows is next
        let x = (0..q).filter(|&y| rest >> y & 1 == 1).min_by_key(|&y| dom[y].len()).unwrap();
        let rest2 = rest & !(1 << x);
        self.placed[d] = x;
        let above = self.known_part(x, d);
        dom[x].for_each(|s| {
            self.count.rows[d] += 1;
            self.x_tour[d + 1] = self.x_tour[d].add_vertex((above | s) as u32);
            if rest2 == 0 {
                self.count.good[d] += 1;
                self.write_down();
                return;
            }
            let dom2 = self.narrow(d, s, rest2, dom);
            #[cfg(debug_assertions)]
            self.audit(d, rest2, dom, &dom2);
            if let Some(dom2) = dom2 {
                self.count.good[d] += 1;
                self.place(d + 1, rest2, &dom2);
            }
        });
    }

    /// The vertex x = placed[d] has just been given the row s. Returns the rows that stay
    /// possible for the vertices in rest, or None if one of them has no row left. If the
    /// result is not None, front[d + 1] and back[d + 1] are the tables of Q u W + x.
    fn narrow(&mut self, d: usize, s: usize, rest: usize, dom: &[Rows; 9]) -> Option<[Rows; 9]> {
        let q = self.pr.q;
        let x = self.placed[d];
        let mut new = *dom;
        // (2)
        for y in 0..q {
            if rest >> y & 1 == 1 {
                new[y] = dom[y].and(self.partners(x, s, y));
                if new[y].is_empty() {
                    return None;
                }
            }
        }
        self.count.partial[d] += 1;
        if d == 0 {
            // (3) is the same as (2) for the first vertex; its tables are known
            let b1 = blocks(q + 1);
            self.front[1].copy_from_slice(&self.front1[s * b1..(s + 1) * b1]);
            self.back[1].copy_from_slice(&self.back1[s * b1..(s + 1) * b1]);
            return Some(new);
        }
        // (3'): upper bounds first, which are cheaper; whatever they remove, (3) removes too
        let row = self.x_tour[d + 1].inn[q + d];
        bounds_of(q + d, &self.front[d], &self.back[d], row, &mut self.cost);
        if !self.keep_rows(d, rest, &mut new) {
            return None;
        }
        // (3)
        let (f, f2) = self.front.split_at_mut(d + 1);
        let (b, b2) = self.back.split_at_mut(d + 1);
        tables_of(&self.x_tour[d + 1], &f[d], &b[d], &mut f2[0], &mut b2[0]);
        costs_of(q + d + 1, &f2[0], &b2[0], &mut self.cost);
        if !self.keep_rows(d + 1, rest, &mut new) {
            return None;
        }
        Some(new)
    }

    /// For every y in rest keep the rows whose entry in `cost` reaches need(U), where U is y
    /// with all placed vertices. The table speaks about the in-set of y in Q + the first
    /// `known` placed vertices. False if some y has no row left.
    #[inline(always)]
    fn keep_rows(&self, known: usize, rest: usize, new: &mut [Rows; 9]) -> bool {
        let q = self.pr.q;
        let w = ((1 << q) - 1) & !rest;
        for y in 0..q {
            if rest >> y & 1 == 1 {
                let from = self.known_part(y, known);
                let need = self.need(w | 1 << y).max(0) as u8;
                let ok = Rows(at_least(&bytes(&self.cost)[from..from + (1 << q)], need));
                new[y] = new[y].and(&ok);
                if new[y].is_empty() {
                    return false;
                }
            }
        }
        true
    }

    /// All rows are chosen: store the tournament, vertex q + v being the vertex v of P.
    fn write_down(&mut self) {
        let q = self.pr.q;
        let mut order = [0usize; 18];
        for i in 0..q {
            order[i] = i;
            order[q + self.placed[i]] = q + i;
        }
        self.count.found.push(self.x_tour[q].relabel(&order[..2 * q]));
    }

    /// Checking build only: for every audit_every-th call the decision of narrow() is made
    /// again from the definitions, with exact indices of the partial tournaments.
    #[cfg(debug_assertions)]
    fn audit(&mut self, d: usize, rest: usize, dom: &[Rows; 9], new: &Option<[Rows; 9]>) {
        self.calls += 1;
        if self.audit_every == 0 || self.calls % self.audit_every != 0 {
            return;
        }
        self.audited[d] += 1;
        let q = self.pr.q;
        let now = self.x_tour[d + 1];
        let mut some_empty = false;
        for y in 0..q {
            if rest >> y & 1 == 0 {
                continue;
            }
            let mut exact = Rows::NONE;
            dom[y].for_each(|s| {
                let t = now.add_vertex((self.known_part(y, d + 1) | s) as u32);
                let last = |m: u32| 1u32 << (q + d + 1) | m;
                let all = last((1 << (q + d + 1)) - 1);
                let two = last(((1 << q) - 1) | 1 << (q + d));
                let w = (0..=d).fold(1usize << y, |a, i| a | 1 << self.placed[i]);
                let ok3 = index::index(&t.induced(all)) as i32 >= self.need_plainly(w);
                let ok2 = index::index(&t.induced(two)) as i32 >= self.need_plainly(1 << y | 1 << self.placed[d]);
                if ok2 && ok3 {
                    exact.insert(s);
                }
            });
            some_empty |= exact.is_empty();
            if let Some(n) = new {
                assert!(n[y] == exact, "wrong rows");
            }
        }
        assert_eq!(new.is_none(), some_empty);
    }

    /// The same for first_rows().
    #[cfg(debug_assertions)]
    fn audit_first(&mut self, dom: &Option<[Rows; 9]>) {
        self.starts += 1;
        if self.audit_every == 0 || self.starts % self.audit_every != 0 {
            return;
        }
        self.audited_first += 1;
        let q = self.pr.q;
        let mut some_empty = false;
        for v in 0..q {
            let mut exact = Rows::NONE;
            for s in 0..1usize << q {
                // v has q - 1 - e(v) losses in T
                let right_size = s.count_ones() as usize + self.p_tour.loss(v) + self.e[v] as usize == q - 1;
                let i = || index::index(&self.q_tour.add_vertex(s as u32)) as i32;
                if right_size && self.allow[v].has(s) && i() >= self.need_plainly(1 << v) {
                    exact.insert(s);
                }
            }
            some_empty |= exact.is_empty();
            if let Some(d) = dom {
                assert!(d[v] == exact, "wrong first rows");
            }
        }
        assert_eq!(dom.is_none(), some_empty);
    }

    /// need(U) computed again from its definition.
    #[cfg(debug_assertions)]
    fn need_plainly(&self, u: usize) -> i32 {
        let q = self.pr.q;
        let r: Vec<usize> = (0..q).filter(|&v| u >> v & 1 == 0).collect();
        let k = r.len() as i32;
        let losses: i32 = r.iter().map(|&v| q as i32 - 1 - self.e[v]).sum();
        // i(T) <= i(Q u U) + i(R) + losses of R - k(k-1)/2
        self.pr.t - index::index_by_search(&self.p_tour.relabel(&r)) as i32 - losses + k * (k - 1) / 2
    }

    /// In-neighbours of y among placed[0..d], as vertices q, q+1, ... of Q u W.
    #[inline(always)]
    fn known_part(&self, y: usize, d: usize) -> usize {
        let q = self.pr.q;
        let mut r = 0;
        for i in 0..d {
            r |= ((self.p_tour.inn[y] >> self.placed[i] & 1) as usize) << (q + i);
        }
        r
    }
}

/// Tables of x, whose last vertex is new; f0, b0 are the tables without it.
fn tables_of(x: &Tour, f0: &[V], b0: &[V], f: &mut [V], b: &mut [V]) {
    let m = x.n - 1;
    if m >= 6 {
        // the in-sets inside X: without the bit of the new vertex
        let mut inn = [0u32; MAXN];
        for a in 0..m {
            inn[a] = x.inn[a] & !(1 << m);
        }
        extend(&inn[..m], f0, b0, x.inn[m], f, b);
    } else {
        plain_front_back(&x.inn[..m + 1], bytes_mut(f), bytes_mut(b));
    }
}

fn bounds_of(m: usize, f: &[V], b: &[V], row: u32, d: &mut [V]) {
    if m >= 6 {
        same_gap_costs(m, f, b, row, d);
    } else {
        plain_same_gap_costs(m, bytes(f), bytes(b), row, bytes_mut(d));
    }
}

fn costs_of(m: usize, f: &[V], b: &[V], d: &mut [V]) {
    if m >= 6 {
        insertion_costs(m, f, b, d);
    } else {
        plain_insertion_costs(m, bytes(f), bytes(b), bytes_mut(d));
    }
}
