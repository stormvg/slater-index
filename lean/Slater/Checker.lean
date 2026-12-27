module

public import Mathlib.Data.Nat.Notation

/-!
# The checker

These functions are evaluated by the kernel of Lean.  They are written with the raw
operations `Nat.add`, `Nat.land`, … and raw numerals because the kernel carries these out
with fast big-number arithmetic and without unfolding type class instances.

A *table* for `m` vertices is one natural number with `2 ^ m` bytes.  Byte `S` belongs to the
set of vertices whose bit mask is `S`.  A tournament on the vertices `0, …, n - 1` is given by
its *code*: row `j` consists of `j` bits, bit `i` says whether `i` beats `j`, and row `j` starts
at position `j (j - 1) / 2` of the code.
-/

@[expose] public section

namespace Slater

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " /' " => Nat.div
local infixl:70 " %' " => Nat.mod
local infixr:80 " ^' " => Nat.pow
local infixl:60 " &' " => Nat.land
local infixl:58 " ^^' " => Nat.xor
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:75 " >>' " => Nat.shiftRight

/-! ### Operations on tables -/

/-- `2 ^ j` bytes in bits -/
def sh (j : ℕ) : ℕ := nat_lit 8 *' nat_lit 2 ^' j
/-- `2 ^ (8 * 2 ^ j)`: one more than the largest number with `2 ^ j` bytes -/
def two (j : ℕ) : ℕ := nat_lit 2 ^' sh j
/-- all bytes 1 -/
def ones (m : ℕ) : ℕ := (two m -' nat_lit 1) /' nat_lit 255
/-- the bytes whose number has bit `j` clear are 255, the others 0 -/
def msk (m j : ℕ) : ℕ := (two m -' nat_lit 1) /' (two j +' nat_lit 1)
/-- bit `j` of `r`, as a number -/
def bit (r j : ℕ) : ℕ := (r >>' j) %' nat_lit 2
/-- `1` if bit `j` of `r` is `0`, and `0` otherwise -/
def nbit (r j : ℕ) : ℕ := nat_lit 1 -' bit r j
/-- byte `S` of the table `X` -/
def lane (X S : ℕ) : ℕ := (X >>' (nat_lit 8 *' S)) %' nat_lit 256
/-- bytewise minimum -/
def pmin (O X Y : ℕ) : ℕ :=
  (fun D => X -' (D &' ((D >>' nat_lit 7 &' O) *' nat_lit 127))) (X +' O *' nat_lit 128 -' Y)
/-- exchange byte `S` with byte `S xor 2 ^ j` -/
def swap (m j Y : ℕ) : ℕ := ((Y &' msk m j) <<' sh j) +' (Y >>' sh j &' msk m j)
/-- exchange byte `S` with the byte of the complement of `S` -/
noncomputable def rev (m X : ℕ) : ℕ := Nat.rec X (fun j Y => swap m j Y) m
/-- byte `S` is the number of common elements of `r` and `S` -/
noncomputable def pcr (r m : ℕ) : ℕ :=
  Nat.rec (nat_lit 0) (fun j X => X +' (X +' bit r j *' ones j) <<' sh j) m

/-! ### Adding a vertex

A state for `m` vertices consists of the table `F` (byte `S`: backward arcs of some order of
`S`), the table `E` (byte `S`: arcs from the complement of `S` into `S`) and the list `C` of
tables (byte `S` of table `y`: how many elements of `S` beat `y`, plus 113 if `y` is not in `S`).
The new vertex `m` is beaten by the vertices of the mask `r`. -/

/-- the tables `C`, raised by one where the new vertex beats `y` -/
noncomputable def kos (m r : ℕ) (C : List ℕ) : ℕ → List ℕ :=
  List.rec (fun _ => []) (fun c _ ih y => (c +' nbit r y *' ones m) :: ih (Nat.succ y)) C
/-- for every `y`, try to put `y` first; `K` is the list of the tables `kos` -/
noncomputable def sweep (m : ℕ) (K : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (fun _ X => X)
    (fun k _ ih y X => ih (Nat.succ y) (pmin (ones m) X (((X &' msk m y) <<' sh y) +' k))) K
/-- `R` rounds of `sweep` -/
noncomputable def sweeps (m : ℕ) (K : List ℕ) (R X : ℕ) : ℕ :=
  Nat.rec X (fun _ Y => sweep m K (nat_lit 0) Y) R
/-- byte `S`: backward arcs of some order of `S` and the new vertex; `R` improvement rounds -/
noncomputable def newG (R m r F : ℕ) (C : List ℕ) : ℕ :=
  sweeps m (kos m r C (nat_lit 0)) R (F +' pcr r m)
/-- the table `F` after adding the vertex `m` -/
noncomputable def newF (R m r F : ℕ) (C : List ℕ) : ℕ := F +' newG R m r F C <<' sh m
/-- the table `E` after adding the vertex `m` -/
noncomputable def newE (m r E : ℕ) : ℕ :=
  (E +' pcr (nat_lit 2 ^' m -' nat_lit 1) m -' pcr r m) +'
    (E +' lane (pcr r m) (nat_lit 2 ^' m -' nat_lit 1) *' ones m -' pcr r m) <<' sh m
/-- joins the lower halves in the first list and the upper halves in the second list to tables for
`m + 1` vertices, and appends the list `last` -/
noncomputable def zipC (m : ℕ) (C : List ℕ) : List ℕ → List ℕ → List ℕ :=
  List.rec (fun _ last => last)
    (fun c _ ih K last => List.rec [] (fun k K' _ => (c +' k <<' sh m) :: ih K' last) K) C
/-- the tables `C` after adding the vertex `m`, with a new last table for `m` itself -/
noncomputable def newC (m r : ℕ) (C : List ℕ) : List ℕ :=
  zipC m C (kos m r C (nat_lit 0)) [(pcr r m +' nat_lit 113 *' ones m) +' pcr r m <<' sh m]

/-- row `j` of a code -/
def row (P j : ℕ) : ℕ := (P >>' (j *' (j -' nat_lit 1) /' nat_lit 2)) %' nat_lit 2 ^' j

/-- The state for the first `n` vertices of the tournament with the given code. -/
noncomputable def buildF (R code : ℕ) (n : ℕ) : ℕ × ℕ × List ℕ :=
  Nat.rec (nat_lit 0, nat_lit 0, [])
    (fun m s => (newF R m (row code m) s.1 s.2.2, newE m (row code m) s.2.1,
      newC m (row code m) s.2.2)) n

/-! ### Inserting one more vertex everywhere

`q` vertices have an unknown relation to the new vertex, `d` further vertices beat it according
to the mask `W`.  Byte `I` of the result bounds the index for the case that the new vertex is
beaten by the set `I` of the first `q` vertices. -/

/-- minimum over the places (first or last part) of the `k` vertices `q, …, q + k - 1`, whose
relation to the new vertex is given by `W` -/
noncomputable def fold (q W k X : ℕ) : ℕ :=
  Nat.rec (fun X => X) (fun j ih X =>
    ih (pmin (ones (q +' j)) (X %' two (q +' j) +' bit W j *' ones (q +' j))
      (X >>' sh (q +' j) +' nbit W j *' ones (q +' j)))) k X
/-- byte `I` of the result is the least value of byte `S` of `X` plus the number of elements in
which `S` and `I` differ -/
noncomputable def dist (q X : ℕ) : ℕ :=
  Nat.rec X (fun j Y => pmin (ones q) Y (swap q j Y +' ones q)) q
/-- byte `S`: backward arcs if `S` is ranked first and its complement after it -/
noncomputable def splits (m F E : ℕ) : ℕ := F +' rev m F +' E

/-! ### The search -/

/-- `f I` for all `I < 2 ^ k` such that byte `I` of `c` is not zero -/
noncomputable def allb (f : ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun base _ => f base) (fun k ih base c =>
    (Nat.beq (c %' two k) (nat_lit 0) || ih base (c %' two k)) &&
    (Nat.beq (c >>' sh k) (nat_lit 0) || ih (base +' nat_lit 2 ^' k) (c >>' sh k))) k

/-- The number that lifts a byte to 128 or more exactly if it is large enough: `k` further low
vertices, the set `R`, are put first, `t` is the target. -/
def thr (q t FP R k : ℕ) : ℕ :=
  nat_lit 128 -' (t +' k *' (k -' nat_lit 1) /' nat_lit 2 -' (q -' nat_lit 1) *' k -' lane FP R)

/-- Low vertices other than the first `d` ones and `j`. -/
def rest (q d j : ℕ) : ℕ :=
  ((nat_lit 2 ^' q -' nat_lit 1) ^^' (nat_lit 2 ^' d -' nat_lit 1)) ^^' nat_lit 2 ^' j

/-- Update the candidate rows of all vertices still to be placed; stop if one has none left. -/
noncomputable def filt (q t P FP d L : ℕ) (cs : List ℕ) : ℕ → (List ℕ → Bool) → Bool :=
  List.rec (fun _ cont => cont []) (fun c _ ih j cont =>
    (fun c' => Nat.beq c' (nat_lit 0) || ih (Nat.succ j) (fun l => cont (c' :: l)))
      (c &' (dist q (fold q (row P j) d L) +'
        thr q t FP (rest q d j) (q -' nat_lit 1 -' d) *' ones q))) cs

/-- `k` low vertices are still to be placed; `cs` lists their candidate rows. -/
noncomputable def search (q t P FP k : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool :=
  Nat.rec (fun _ _ _ _ => false) (fun k ih F E C cs =>
    List.rec true (fun c cs' _ => allb (fun I =>
      (fun m r => (fun F' E' C' =>
          filt q t P FP (q -' k) (splits (Nat.succ m) F' E') cs' (q -' k) (fun l => ih F' E' C' l))
        (newF (nat_lit 2) m r F C) (newE m r E) (newC m r C))
      (q +' q -' nat_lit 1 -' k) (I +' row P (q -' nat_lit 1 -' k) *' nat_lit 2 ^' q))
      q (nat_lit 0) c) cs) k

/-- Candidate rows of the low vertices before any of them is placed. -/
noncomputable def init (q t FP DQ : ℕ) (CP : List ℕ) : ℕ → List ℕ :=
  List.rec (fun _ => []) (fun c _ ih j =>
    ((DQ +' thr q t FP (rest q (nat_lit 0) j) (q -' nat_lit 1) *' ones q) &'
      (((nat_lit 127 +' q -' lane c (nat_lit 2 ^' q -' nat_lit 1)) *' ones q -'
        pcr (nat_lit 2 ^' q -' nat_lit 1) q) &' ones q *' nat_lit 128)) :: ih (Nat.succ j)) CP

/-- one of the numbers is `0` -/
noncomputable def anyz (l : List ℕ) : Bool :=
  List.rec false (fun c _ ih => Nat.beq c (nat_lit 0) || ih) l

/-- only the candidates `lo, …, hi - 1` -/
def cut (lo hi c : ℕ) : ℕ :=
  ((c %' nat_lit 2 ^' (nat_lit 8 *' hi)) >>' (nat_lit 8 *' lo)) <<' (nat_lit 8 *' lo)
/-- `cut` for the first vertex of `P`, no change for the others -/
noncomputable def cutHead (lo hi : ℕ) (cs : List ℕ) : List ℕ :=
  List.rec [] (fun c cs' _ => cut lo hi c :: cs') cs

/-- All tournaments with low half `P` and high half `Q` (codes) are refuted in which the set of
vertices of `Q` that beat the first vertex of `P` is one of the masks `lo, …, hi - 1`. -/
noncomputable def refute (q t P Q lo hi : ℕ) : Bool :=
  (fun sP sQ => (fun cs => anyz cs ||
      search q t P sP.1 q sQ.1 sQ.2.1 sQ.2.2 (cutHead lo hi cs))
      (init q t sP.1 (dist q (splits q sQ.1 sQ.2.1)) sP.2.2 (nat_lit 0)))
    (buildF q P q) (buildF q Q q)

/-- All pairs of codes from two lists are refuted. -/
noncomputable def pairsOK (q t : ℕ) (Ps Qs : List ℕ) : Bool :=
  List.rec true (fun P _ ih =>
    List.rec true (fun Q _ ih' => refute q t P Q (nat_lit 0) (nat_lit 2 ^' q) && ih') Qs && ih) Ps

end Slater
