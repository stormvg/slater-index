// SPDX-License-Identifier: Apache-2.0
//! Cost tables on the cube of vertex sets.
//!
//! An order of the vertices of a tournament on X is a path from {} to X that adds one
//! vertex at a time. Adding a to A costs the number of vertices of X \ A that beat a:
//! they come later, so these arcs are backward. Define
//!   front[A] = least cost of a path from {} to A,
//!   back[A]  = least cost of a path from A to X.
//! Then front[X] = back[{}] = i(X), and front[A] + back[A] is the least number of
//! backward arcs over all orders of X in which the vertices of A come first.
//!
//! If a further vertex w, beaten exactly by the vertices in S, is put between A and
//! X \ A, it adds |A \ S| (earlier vertices beaten by w) + |S \ A| (later vertices that
//! beat w) backward arcs. Hence
//!   i(X + w) = min over A of front[A] + back[A] + |A xor S|                      (*)
//! for all S at once: one pass over the coordinates of the cube ("spread").

/// 64 bytes. A table on m >= 6 vertices is a slice of 2^(m-6) blocks; the lowest six
/// vertices select the byte inside the block.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
pub struct V(pub [u8; 64]);

impl V {
    #[inline(always)]
    pub const fn all(x: u8) -> V {
        V([x; 64])
    }
}

/// The three operations on blocks, written out byte by byte ...
#[cfg(not(target_feature = "avx512bw"))]
impl V {
    #[inline(always)]
    fn plus(self, o: V) -> V {
        let mut r = self;
        for i in 0..64 {
            r.0[i] = r.0[i].wrapping_add(o.0[i]);
        }
        r
    }
    #[inline(always)]
    fn min(self, o: V) -> V {
        let mut r = self;
        for i in 0..64 {
            r.0[i] = r.0[i].min(o.0[i]);
        }
        r
    }
    /// Entry A of the result is entry A xor S of self, S = 1, 2, 4, 8, 16 or 32.
    #[inline(always)]
    fn flip<const S: usize>(self) -> V {
        let mut r = self;
        for i in 0..64 {
            r.0[i] = self.0[i ^ S];
        }
        r
    }
}

/// ... and as single instructions where the processor has them.
#[cfg(target_feature = "avx512bw")]
impl V {
    #[inline(always)]
    fn plus(self, o: V) -> V {
        use std::arch::x86_64::*;
        unsafe { std::mem::transmute(_mm512_add_epi8(std::mem::transmute(self), std::mem::transmute(o))) }
    }
    #[inline(always)]
    fn min(self, o: V) -> V {
        use std::arch::x86_64::*;
        unsafe { std::mem::transmute(_mm512_min_epu8(std::mem::transmute(self), std::mem::transmute(o))) }
    }
    /// Entry A of the result is entry A xor S of self, S = 1, 2, 4, 8, 16 or 32.
    #[inline(always)]
    fn flip<const S: usize>(self) -> V {
        use std::arch::x86_64::*;
        // inside every group of 16 bytes: position i takes the byte i xor S
        const fn inside(s: usize) -> V {
            let mut t = [0u8; 64];
            let mut i = 0;
            while i < 64 {
                t[i] = ((i & 15) ^ (s & 15)) as u8;
                i += 1;
            }
            V(t)
        }
        unsafe {
            let x: __m512i = std::mem::transmute(self);
            std::mem::transmute(match S {
                16 => _mm512_shuffle_i64x2::<0b10_11_00_01>(x, x), // groups 1 0 3 2
                32 => _mm512_shuffle_i64x2::<0b01_00_11_10>(x, x), // groups 2 3 0 1
                _ => _mm512_shuffle_epi8(x, std::mem::transmute(const { inside(S) })),
            })
        }
    }
}

pub fn bytes(v: &[V]) -> &[u8] {
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, v.len() * 64) }
}
pub fn bytes_mut(v: &mut [V]) -> &mut [u8] {
    unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, v.len() * 64) }
}

/// For sets s and A of the six low vertices: MISSING[s] has at A the number |s \ A|,
/// BEYOND[s] the number |A \ s|.
static MISSING: [V; 64] = sizes(true);
static BEYOND: [V; 64] = sizes(false);
const fn sizes(missing: bool) -> [V; 64] {
    let mut t = [V::all(0); 64];
    let mut s = 0;
    while s < 64 {
        let mut a: usize = 0;
        while a < 64 {
            t[s].0[a] = (if missing { s & !a } else { a & !s }).count_ones() as u8;
            a += 1;
        }
        s += 1;
    }
    t
}
/// FAR marks steps that do not exist. It is larger than every true entry, and no sum exceeds
/// a byte: for up to 17 vertices front[A] is at most half of the arcs inside A plus all arcs
/// between A and the rest, a(a-1)/4 + a(17-a) <= 93, and back[A] at most 68; a new vertex adds
/// at most 17, so all entries are at most 110; a step costs at most 17 + FAR, together 247.
const FAR: u8 = 120;
/// WITHOUT[a] has FAR at the sets that do not contain a, WITH[a] at those that do.
static WITHOUT: [V; 6] = marks(0);
static WITH: [V; 6] = marks(1);
const fn marks(bit: usize) -> [V; 6] {
    let mut t = [V::all(0); 6];
    let mut a = 0;
    while a < 6 {
        let mut s = 0;
        while s < 64 {
            if s >> a & 1 == bit {
                t[a].0[s] = FAR;
            }
            s += 1;
        }
        a += 1;
    }
    t
}

#[inline(always)]
fn ones(x: usize) -> u8 {
    x.count_ones() as u8
}

/// Lower x inside a block until x[A] <= x[A xor a] + step[a][A] for all six low
/// vertices a. A path inside the block has at most six steps, so six rounds suffice.
#[inline(always)]
fn settle(mut x: V, step: &[V; 6]) -> V {
    for _ in 0..6 {
        let y0 = x.flip::<1>().plus(step[0]).min(x.flip::<2>().plus(step[1]));
        let y1 = x.flip::<4>().plus(step[2]).min(x.flip::<8>().plus(step[3]));
        let y2 = x.flip::<16>().plus(step[4]).min(x.flip::<32>().plus(step[5]));
        x = x.min(y0.min(y1).min(y2));
    }
    x
}

/// The tournament on X (in-sets `inn`, m = |X| >= 6, tables `front` and `back`) gets a
/// new vertex v with number m, beaten exactly by the vertices in s.
/// Writes the tables of X + v (2^(m+1) entries) to ff and bb.
pub fn extend(inn: &[u32], front: &[V], back: &[V], s: u32, ff: &mut [V], bb: &mut [V]) {
    let m = inn.len();
    assert!(m >= 6);
    let half = 1usize << (m - 6); // number of blocks of the old tables
    let (front, back) = (&front[..half], &back[..half]);
    let (ff0, ff1) = ff[..2 * half].split_at_mut(half); // v not yet placed / v placed
    let (bb0, bb1) = bb[..2 * half].split_at_mut(half);
    let s_low = s as usize & 63;
    let s_high = s as usize >> 6;

    for hi in 0..half {
        // v comes later and beats the members of A outside s
        ff0[hi] = front[hi].plus(BEYOND[s_low]).plus(V::all(ones(hi & !s_high)));
        // v is placed, the remaining path does not see it any more
        bb1[hi] = back[hi];
    }
    for hi in 0..half {
        // first possibility: v is the last vertex placed so far
        let mut x = ff0[hi].plus(MISSING[s_low]).plus(V::all(ones(s_high & !hi)));
        // otherwise the last one is a member a of A
        let mut rest = hi;
        while rest != 0 {
            let a = rest.trailing_zeros() as usize;
            rest &= rest - 1;
            let i = inn[a + 6] as usize;
            x = x.min(ff1[hi & !(1 << a)].plus(MISSING[i & 63]).plus(V::all(ones(i >> 6 & !hi))));
        }
        let mut step = [V::all(0); 6];
        for a in 0..6 {
            let i = inn[a] as usize;
            step[a] = MISSING[i & 63].plus(WITHOUT[a]).plus(V::all(ones(i >> 6 & !hi)));
        }
        ff1[hi] = settle(x, &step);
    }
    for hi in (0..half).rev() {
        // first possibility: v is the next vertex
        let mut x = back[hi].plus(MISSING[s_low]).plus(V::all(ones(s_high & !hi)));
        // otherwise the next one is a vertex a outside A; it also pays if v beats it
        let mut rest = (half - 1) & !hi;
        while rest != 0 {
            let a = rest.trailing_zeros() as usize;
            rest &= rest - 1;
            let i = inn[a + 6] as usize;
            let v_beats_a = 1 - (s_high >> a & 1) as u8;
            x = x.min(bb0[hi | 1 << a].plus(MISSING[i & 63]).plus(V::all(ones(i >> 6 & !hi) + v_beats_a)));
        }
        let mut step = [V::all(0); 6];
        for a in 0..6 {
            let i = inn[a] as usize;
            let v_beats_a = 1 - (s_low >> a & 1) as u8;
            step[a] = MISSING[i & 63].plus(WITH[a]).plus(V::all(ones(i >> 6 & !hi) + v_beats_a));
        }
        bb0[hi] = settle(x, &step);
    }
}

/// i(X + w) for every possible in-set S of a further vertex w: d[S] := min over A of
/// front[A] + back[A] + |A xor S|, for all sets S of the m >= 6 vertices of X.
pub fn insertion_costs(m: usize, front: &[V], back: &[V], d: &mut [V]) {
    let blocks = 1usize << (m - 6);
    let (front, back, d) = (&front[..blocks], &back[..blocks], &mut d[..blocks]);
    for hi in 0..blocks {
        d[hi] = front[hi].plus(back[hi]);
    }
    spread(m, d);
}

/// Upper bounds for i(X + x + y), x beaten by the vertices in s, for every possible in-set S
/// of y inside X: d[S] := min over A of front[A] + back[A] + |A xor s| + |A xor S|. Both are
/// put between A and X \ A, in the order that makes the arc between them forward.
pub fn same_gap_costs(m: usize, front: &[V], back: &[V], s: u32, d: &mut [V]) {
    let blocks = 1usize << (m - 6);
    let (front, back, d) = (&front[..blocks], &back[..blocks], &mut d[..blocks]);
    let differ = MISSING[s as usize & 63].plus(BEYOND[s as usize & 63]);
    for hi in 0..blocks {
        d[hi] = front[hi].plus(back[hi]).plus(differ).plus(V::all(ones(hi ^ s as usize >> 6)));
    }
    spread(m, d);
}

/// d[S] := min over A of d[A] + |A xor S|, one coordinate after the other.
#[inline(always)]
fn spread(m: usize, d: &mut [V]) {
    let one = V::all(1);
    for x in d.iter_mut() {
        *x = x.min(x.flip::<1>().plus(one));
        *x = x.min(x.flip::<2>().plus(one));
        *x = x.min(x.flip::<4>().plus(one));
        *x = x.min(x.flip::<8>().plus(one));
        *x = x.min(x.flip::<16>().plus(one));
        *x = x.min(x.flip::<32>().plus(one));
    }
    for b in 0..m - 6 {
        let gap = 1usize << b;
        for base in (0..d.len()).step_by(2 * gap) {
            for i in base..base + gap {
                let (x, y) = (d[i], d[i + gap]);
                d[i] = x.min(y.plus(one));
                d[i + gap] = y.min(x.plus(one));
            }
        }
    }
}

/// The set of positions i < 512 with d[i] >= x, as a bit set.
#[inline(always)]
pub fn at_least(d: &[u8], x: u8) -> [u64; 8] {
    let mut r = [0u64; 8];
    #[cfg(target_feature = "avx512bw")]
    if d.len() % 64 == 0 {
        use std::arch::x86_64::*;
        for (i, c) in d.chunks_exact(64).enumerate() {
            unsafe {
                r[i] = _mm512_cmpge_epu8_mask(_mm512_loadu_si512(c.as_ptr() as *const _), _mm512_set1_epi8(x as i8));
            }
        }
        return r;
    }
    for (i, &y) in d.iter().enumerate() {
        r[i >> 6] |= ((y >= x) as u64) << (i & 63);
    }
    r
}

/// Plain versions of these tables, straight from the definitions, for any m.
/// Used for the halves themselves, for fewer than six vertices and in the tests.
pub fn plain_front_back(inn: &[u32], front: &mut [u8], back: &mut [u8]) {
    let m = inn.len();
    let full = (1usize << m) - 1;
    let step = |a_set: usize, a: usize| (inn[a] as usize & !a_set).count_ones() as u8;
    front[0] = 0;
    for a_set in 1..=full {
        front[a_set] = (0..m)
            .filter(|&a| a_set >> a & 1 == 1)
            .map(|a| front[a_set & !(1 << a)] + step(a_set, a))
            .min()
            .unwrap();
    }
    back[full] = 0;
    for a_set in (0..full).rev() {
        back[a_set] = (0..m)
            .filter(|&a| a_set >> a & 1 == 0)
            .map(|a| back[a_set | 1 << a] + step(a_set, a))
            .min()
            .unwrap();
    }
}
pub fn plain_insertion_costs(m: usize, front: &[u8], back: &[u8], d: &mut [u8]) {
    for a in 0..1usize << m {
        d[a] = front[a] + back[a];
    }
    plain_spread(m, d);
}
pub fn plain_same_gap_costs(m: usize, front: &[u8], back: &[u8], s: u32, d: &mut [u8]) {
    for a in 0..1usize << m {
        d[a] = front[a] + back[a] + (a as u32 ^ s).count_ones() as u8;
    }
    plain_spread(m, d);
}
fn plain_spread(m: usize, d: &mut [u8]) {
    for b in 0..m {
        for i in 0..1usize << m {
            if i >> b & 1 == 0 {
                let (x, y) = (d[i], d[i | 1 << b]);
                d[i] = x.min(y + 1);
                d[i | 1 << b] = y.min(x + 1);
            }
        }
    }
}
