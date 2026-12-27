module

public import Slater.Lanes
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.List.Nodup

/-!
# Orders of vertex sets and their backward arcs

Vertices are natural numbers, `b i j` says that `i` beats `j`, and a set of vertices is a
natural number used as a bit mask.  An order is a list; an arc is *backward* if the later
vertex beats the earlier one.  `Ord b S c` says that some order of the set `S` has exactly
`c` backward arcs.
-/

@[expose] public section

namespace Slater

open Finset

/-- The number of `i < m` with `p i`. -/
def cnt (m : ℕ) (p : ℕ → Bool) : ℕ := ∑ i ∈ range m, (p i).toNat

variable {m n : ℕ} {p q : ℕ → Bool}

theorem cnt_succ (m : ℕ) (p : ℕ → Bool) : cnt (m + 1) p = cnt m p + (p m).toNat :=
  sum_range_succ _ _

theorem cnt_congr (h : ∀ i < m, p i = q i) : cnt m p = cnt m q :=
  Finset.sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem cnt_le (m : ℕ) (p : ℕ → Bool) : cnt m p ≤ m := by
  induction m with
  | zero => simp [cnt]
  | succ m ih => rw [cnt_succ]; have := (p m).toNat_le; omega

theorem cnt_add : cnt m p + cnt m q = ∑ i ∈ range m, ((p i).toNat + (q i).toNat) := by
  simp only [cnt, sum_add_distrib]

theorem cnt_true (m : ℕ) : cnt m (fun _ => true) = m := by simp [cnt]

/-- Raising the bound changes nothing if the predicate fails beyond it. -/
theorem cnt_of_le (hmn : m ≤ n) (h : ∀ i, m ≤ i → i < n → p i = false) : cnt n p = cnt m p := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [cnt_succ, ih fun i h1 h2 => h i h1 (by omega), h n hn (by omega)]; rfl

/-! ### Orders -/

/-- Number of backward arcs of an order: the first vertex `x` contributes the later vertices
that beat it. -/
def cost (b : ℕ → ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | x :: l => l.countP (fun y => b y x) + cost b l

/-- `l` lists the elements of the set with mask `S`, each once. -/
def Enum (l : List ℕ) (S : ℕ) : Prop := l.Nodup ∧ ∀ i, i ∈ l ↔ S.testBit i = true

/-- Some order of the set `S` has exactly `c` backward arcs. -/
def Ord (b : ℕ → ℕ → Bool) (S c : ℕ) : Prop := ∃ l, Enum l S ∧ cost b l = c

/-- `b` is a tournament (on all natural numbers). -/
structure Tour (b : ℕ → ℕ → Bool) : Prop where
  irrefl : ∀ i, b i i = false
  anti : ∀ i j, i ≠ j → b i j = !b j i

variable {b : ℕ → ℕ → Bool} {l l₁ l₂ : List ℕ} {S S₁ S₂ c c₁ c₂ : ℕ}

theorem lt_of_testBit {i : ℕ} (hS : S < 2 ^ m) (h : S.testBit i = true) : i < m := by
  by_contra hi
  have : S < 2 ^ i := lt_of_lt_of_le hS (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_lt_two_pow this] at h
  exact absurd h (by simp)

theorem Enum.toFinset (h : Enum l S) (hS : S < 2 ^ m) :
    l.toFinset = (range m).filter fun i => S.testBit i = true := by
  ext i
  rw [List.mem_toFinset, h.2, Finset.mem_filter, mem_range]
  exact ⟨fun hi => ⟨lt_of_testBit hS hi, hi⟩, fun hi => hi.2⟩

theorem sum_enum (h : Enum l S) (hS : S < 2 ^ m) (f : ℕ → ℕ) :
    (l.map f).sum = ∑ x ∈ range m, if S.testBit x then f x else 0 := by
  rw [← List.sum_toFinset f h.1, h.toFinset hS, Finset.sum_filter]

theorem countP_eq_sum (l : List ℕ) (p : ℕ → Bool) :
    l.countP p = (l.map fun i => (p i).toNat).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p x <;> simp [add_comm]

theorem countP_enum (h : Enum l S) (hS : S < 2 ^ m) (p : ℕ → Bool) :
    l.countP p = cnt m fun i => S.testBit i && p i := by
  rw [countP_eq_sum, sum_enum h hS]
  exact Finset.sum_congr rfl fun i _ => by beta_reduce; cases S.testBit i <;> simp

theorem length_enum (h : Enum l S) (hS : S < 2 ^ m) : l.length = cnt m S.testBit := by
  have := countP_enum h hS fun _ => true
  simpa using this

theorem cost_append (b : ℕ → ℕ → Bool) (l₁ l₂ : List ℕ) :
    cost b (l₁ ++ l₂) = cost b l₁ + cost b l₂ + (l₁.map fun x => l₂.countP fun y => b y x).sum := by
  induction l₁ with
  | nil => simp [cost]
  | cons x l ih =>
    rw [List.cons_append, cost, ih, cost, List.countP_append, List.map_cons, List.sum_cons]; ring

theorem two_mul_cost_le (b : ℕ → ℕ → Bool) (l : List ℕ) :
    2 * cost b l + l.length ≤ l.length * l.length := by
  induction l with
  | nil => simp [cost]
  | cons x l ih =>
    have h1 : l.countP (fun y => b y x) ≤ l.length := List.countP_le_length
    rw [cost, List.length_cons]
    nlinarith

/-- An order of at most `m` vertices has at most `m (m - 1) / 2` backward arcs. -/
theorem Ord.le (h : Ord b S c) (hS : S < 2 ^ m) : 2 * c + m ≤ m * m := by
  obtain ⟨l, hl, rfl⟩ := h
  have h1 := two_mul_cost_le b l
  have h2 : l.length ≤ m := by rw [length_enum hl hS]; exact cnt_le _ _
  generalize l.length = k at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
  have h3 := Nat.le_mul_self d
  have h4 : (k + d) * (k + d) = k * k + 2 * (k * d) + d * d := by ring
  omega

theorem Ord.zero (b : ℕ → ℕ → Bool) : Ord b 0 0 := ⟨[], ⟨List.nodup_nil, by simp⟩, rfl⟩

/-- Put a new vertex first. -/
theorem Ord.cons {y : ℕ} (h : Ord b S c) (hS : S < 2 ^ m) (hy : S.testBit y = false) :
    Ord b (S ^^^ 2 ^ y) ((cnt m fun i => S.testBit i && b i y) + c) := by
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨y :: l, ⟨List.nodup_cons.2 ⟨fun h1 => ?_, hl.1⟩, fun i => ?_⟩, ?_⟩
  · rw [hl.2, hy] at h1; exact absurd h1 (by simp)
  · rw [List.mem_cons, hl.2]
    by_cases hi : i = y
    · subst hi; rw [testBit_xor_two_pow_self, hy]; simp
    · rw [testBit_xor_two_pow_ne hi]; simp [hi]
  · rw [cost, countP_enum hl hS]

/-- The number of arcs from the complement of `S` (within the first `m` vertices) into `S`. -/
def cross (b : ℕ → ℕ → Bool) (m S : ℕ) : ℕ :=
  ∑ x ∈ range m, if S.testBit x then cnt m (fun i => !S.testBit i && b i x) else 0

theorem testBit_compl (S i m : ℕ) (hi : i < m) : (S ^^^ (2 ^ m - 1)).testBit i = !S.testBit i := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]; simp [hi]

theorem compl_lt (hS : S < 2 ^ m) : S ^^^ (2 ^ m - 1) < 2 ^ m :=
  Nat.xor_lt_two_pow hS (by have : 0 < 2 ^ m := by positivity
                            omega)

/-- Order `S` first, then the rest of the first `m` vertices. -/
theorem Ord.join (h₁ : Ord b S c₁) (h₂ : Ord b (S ^^^ (2 ^ m - 1)) c₂) (hS : S < 2 ^ m) :
    Ord b (2 ^ m - 1) (c₁ + c₂ + cross b m S) := by
  obtain ⟨l₁, h1, rfl⟩ := h₁
  obtain ⟨l₂, h2, rfl⟩ := h₂
  have hd : ∀ i, i ∈ l₁ ++ l₂ ↔ i < m := fun i => by
    rw [List.mem_append, h1.2, h2.2]
    by_cases hi : i < m
    · rw [testBit_compl _ _ _ hi]; simp [hi]
    · simp only [hi, iff_false, not_or]
      exact ⟨fun h => hi (lt_of_testBit hS h), fun h => hi (lt_of_testBit (compl_lt hS) h)⟩
  refine ⟨l₁ ++ l₂, ⟨List.nodup_append.2 ⟨h1.1, h2.1, fun x hx y hy hxy => ?_⟩, fun i => ?_⟩, ?_⟩
  · subst hxy
    rw [h1.2] at hx; rw [h2.2, testBit_compl _ _ _ (lt_of_testBit hS hx), hx] at hy
    exact absurd hy (by simp)
  · rw [hd, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  · rw [cost_append, sum_enum h1 hS, cross]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [countP_enum h2 (compl_lt hS)]
    split_ifs
    · exact cnt_congr fun i hi => by rw [testBit_compl _ _ _ hi]
    · rfl

/-- Order `S` first, then the vertex `y`, then the rest of the first `m` vertices. -/
theorem Ord.insert (hb : Tour b) {y : ℕ} (h₁ : Ord b S c₁) (h₂ : Ord b (S ^^^ (2 ^ m - 1)) c₂)
    (hS : S < 2 ^ m) (hy : m ≤ y) :
    Ord b ((2 ^ m - 1) ^^^ 2 ^ y)
      (c₁ + c₂ + cross b m S + cnt m fun i => S.testBit i ^^ b i y) := by
  obtain ⟨l₁, h1, rfl⟩ := h₁
  obtain ⟨l₂, h2, rfl⟩ := h₂
  have e1 : ∀ i ∈ l₁, i < m := fun i hi => lt_of_testBit hS ((h1.2 i).1 hi)
  have e2 : ∀ i ∈ l₂, i < m := fun i hi => lt_of_testBit (compl_lt hS) ((h2.2 i).1 hi)
  have hd : ∀ i, (i ∈ l₁ ∨ i ∈ l₂) ↔ i < m := fun i => by
    refine ⟨fun h => h.elim (e1 i) (e2 i), fun hi => ?_⟩
    rw [h1.2, h2.2, testBit_compl _ _ _ hi]; simp
  refine ⟨l₁ ++ y :: l₂, ⟨List.nodup_append.2 ⟨h1.1, List.nodup_cons.2
    ⟨fun h => by have := e2 y h; omega, h2.1⟩, fun x hx z hz hxz => ?_⟩, fun i => ?_⟩, ?_⟩
  · subst hxz
    have hx' := e1 x hx
    rcases List.mem_cons.1 hz with rfl | hz
    · omega
    · rw [h1.2] at hx; rw [h2.2, testBit_compl _ _ _ hx', hx] at hz
      exact absurd hz (by simp)
  · rw [List.mem_append, List.mem_cons]
    have e3 : (i ∈ l₁ ∨ i = y ∨ i ∈ l₂) ↔ (i < m ∨ i = y) := by rw [← hd]; tauto
    rw [e3]
    by_cases hi : i = y
    · subst hi
      rw [testBit_xor_two_pow_self, Nat.testBit_two_pow_sub_one]
      simp [show ¬ i < m by omega]
    · rw [testBit_xor_two_pow_ne hi, Nat.testBit_two_pow_sub_one]; simp [hi]
  · have e4 : (l₁.map fun x => (y :: l₂).countP fun z => b z x).sum =
        cross b m S + cnt m fun i => S.testBit i && b y i := by
      rw [sum_enum h1 hS, cross, cnt, ← sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [List.countP_cons, countP_enum h2 (compl_lt hS)]
      cases S.testBit x
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        congr 1
        · exact cnt_congr fun i hi => by rw [testBit_compl _ _ _ hi]
        · cases b y x <;> rfl
    rw [cost_append, cost, e4, countP_enum h2 (compl_lt hS)]
    have e5 : (cnt m fun i => (S ^^^ (2 ^ m - 1)).testBit i && b i y) +
        (cnt m fun i => S.testBit i && b y i) = cnt m fun i => S.testBit i ^^ b i y := by
      rw [cnt_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      rw [testBit_compl _ _ _ hi, hb.anti y i (by omega)]
      beta_reduce
      cases S.testBit i <;> cases b i y <;> rfl
    omega

/-- Twice the number of arcs inside a set of `k` vertices is `k (k - 1)`. -/
theorem two_mul_arcs (hb : Tour b) (h : l.Nodup) :
    2 * (l.map fun x => l.countP fun y => b y x).sum + l.length = l.length * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.nodup_cons] at h
    have ih := ih h.2
    have e1 : (l.map fun z => (x :: l).countP fun y => b y z).sum =
        (l.map fun z => l.countP fun y => b y z).sum + l.countP fun z => b x z := by
      rw [countP_eq_sum, ← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun z _ => ?_
      rw [List.countP_cons]; cases b x z <;> rfl
    have e2 : (l.countP fun y => b y x) + l.countP (fun z => b x z) = l.length := by
      rw [List.length_eq_countP_add_countP (fun y => b y x) (l := l)]
      congr 1
      refine List.countP_congr fun z hz => ?_
      have hzx : x ≠ z := fun h' => h.1 (h' ▸ hz)
      rw [hb.anti x z hzx]; cases b z x <;> simp
    rw [List.map_cons, List.sum_cons, e1, List.countP_cons, hb.irrefl, List.length_cons]
    have e3 : (l.length + 1) * (l.length + 1) = l.length * l.length + 2 * l.length + 1 := by ring
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    omega

/-- Put a set `R` of `k` vertices with at most `h` losses each first: this costs at most
`h k - k (k - 1) / 2` arcs between `R` and the rest. -/
theorem Ord.lowFirst (hb : Tour b) {R W r w N h : ℕ} (hr : Ord b R r) (hw : Ord b W w)
    (hRW : ∀ i, (R.testBit i || W.testBit i) = decide (i < N))
    (hd : ∀ i, R.testBit i = true → W.testBit i = false)
    (hlow : ∀ x < N, R.testBit x = true → (cnt N fun i => b i x) ≤ h) :
    ∃ c, Ord b (2 ^ N - 1) c ∧
      c + cnt N R.testBit * (cnt N R.testBit - 1) / 2 ≤ r + w + h * cnt N R.testBit := by
  obtain ⟨l₁, h1, rfl⟩ := hr
  obtain ⟨l₂, h2, rfl⟩ := hw
  have hN : ∀ i, i ∈ l₁ ++ l₂ ↔ i < N := fun i => by
    have := hRW i
    rw [List.mem_append, h1.2, h2.2, ← Bool.or_eq_true, this, decide_eq_true_eq]
  have hnd : (l₁ ++ l₂).Nodup := List.nodup_append.2 ⟨h1.1, h2.1, fun x hx y hy hxy => by
    subst hxy
    rw [h1.2] at hx; rw [h2.2, hd x hx] at hy; exact absurd hy (by simp)⟩
  have hen : Enum (l₁ ++ l₂) (2 ^ N - 1) :=
    ⟨hnd, fun i => by rw [hN, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]⟩
  have hR : R < 2 ^ N := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have := hRW i
    rw [decide_eq_false (by omega)] at this
    simpa using (Bool.or_eq_false_iff.1 this).1
  refine ⟨_, ⟨l₁ ++ l₂, hen, rfl⟩, ?_⟩
  rw [cost_append, ← length_enum h1 hR]
  have e1 := two_mul_arcs hb h1.1
  have e2 : (l₁.map fun x => (l₁ ++ l₂).countP fun y => b y x).sum ≤ h * l₁.length := by
    rw [mul_comm]
    have := List.sum_le_length_nsmul (l₁.map fun x => (l₁ ++ l₂).countP fun y => b y x) h
      fun z hz => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
        rw [countP_enum (m := N) hen (by have : 0 < 2 ^ N := by positivity
                                         omega)]
        have hx' : x < N := (hN x).1 (List.mem_append_left _ hx)
        refine le_trans (le_of_eq (cnt_congr fun i hi => ?_)) (hlow x hx' ((h1.2 x).1 hx))
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]
    simpa using this
  have e3 : (l₁.map fun x => (l₁ ++ l₂).countP fun y => b y x).sum =
      (l₁.map fun x => l₁.countP fun y => b y x).sum +
        (l₁.map fun x => l₂.countP fun y => b y x).sum := by
    rw [← List.sum_map_add]
    congr 1
    exact List.map_congr_left fun x _ => List.countP_append
  have e4 : l₁.length * (l₁.length - 1) / 2 = (l₁.map fun x => l₁.countP fun y => b y x).sum := by
    have : l₁.length * (l₁.length - 1) = l₁.length * l₁.length - l₁.length := by
      rw [Nat.mul_sub, mul_one]
    omega
  omega

/-! ### Renaming and reversing -/

theorem cost_map (b : ℕ → ℕ → Bool) (e : ℕ → ℕ) (l : List ℕ) :
    cost b (l.map e) = cost (fun i j => b (e i) (e j)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, cost, cost, ih, List.countP_map]; rfl

theorem cost_reverse (b : ℕ → ℕ → Bool) (l : List ℕ) :
    cost (fun i j => b j i) l.reverse = cost b l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : (l.reverse.map fun z => [x].countP fun y => b z y).sum = l.countP fun y => b y x := by
      rw [← List.countP_reverse, countP_eq_sum]
      congr 1
      exact List.map_congr_left fun z _ => by rw [List.countP_cons]; cases b z x <;> rfl
    rw [List.reverse_cons, cost_append, ih, e]
    simp only [cost, List.countP_nil]
    omega

theorem Tour.reverse (hb : Tour b) : Tour fun i j => b j i :=
  ⟨hb.irrefl, fun i j h => hb.anti j i h.symm⟩

theorem Tour.comap (hb : Tour b) {e : ℕ → ℕ} (he : Function.Injective e) :
    Tour fun i j => b (e i) (e j) :=
  ⟨fun _ => hb.irrefl _, fun _ _ h => hb.anti _ _ fun h' => h (he h')⟩

theorem Ord.reverse (h : Ord b S c) : Ord (fun i j => b j i) S c := by
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨l.reverse, ⟨List.nodup_reverse.2 hl.1, fun i => by rw [List.mem_reverse, hl.2]⟩,
    cost_reverse b l⟩

/-- An order of a set of renamed vertices. -/
theorem Ord.shift {q : ℕ} (h : Ord (fun i j => b (q + i) (q + j)) S c) : Ord b (S <<< q) c := by
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨l.map (q + ·), ⟨hl.1.map fun _ _ h => by simpa using h, fun i => ?_⟩, cost_map _ _ _⟩
  rw [List.mem_map, Nat.testBit_shiftLeft]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hl.2] at hj; simp [hj]
  · intro h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨i - q, (hl.2 _).2 h.2, by omega⟩

end Slater
