module

public import Slater.Checker
public import Slater.Order

/-!
# The tables are what they are meant to be

`Inv b m F E C` says that `F`, `E`, `C` are the tables of the tournament `b` on its first `m`
vertices.  `Inv.new` shows that the checker's step keeps this true when a vertex is added.
-/

@[expose] public section

namespace Slater

open Finset

variable {m n j k : ℕ} {f g : ℕ → ℕ} {b : ℕ → ℕ → Bool}

/-! ### Single operations -/

theorem ones_eq (m : ℕ) : ones m = enc (2 ^ m) fun _ => 1 := by
  have h : ones m = (2 ^ (8 * 2 ^ m) - 1) / 255 := rfl
  rw [h, pow_mul, show 2 ^ 8 = 256 by norm_num, ← enc_one, Nat.mul_div_cancel _ (by norm_num)]

theorem msk_eq (hj : j < m) : msk m j = enc (2 ^ m) fun S => if S.testBit j then 0 else 255 :=
  (enc_msk hj).symm

theorem bit_eq (r j : ℕ) : bit r j = (r.testBit j).toNat := by
  rw [Nat.toNat_testBit, ← Nat.shiftRight_eq_div_pow]; rfl

theorem nbit_eq (r j : ℕ) : nbit r j = (!r.testBit j).toNat := by
  have h : nbit r j = 1 - bit r j := rfl
  rw [h, bit_eq]; cases r.testBit j <;> rfl

theorem lane_eq (h : ∀ S < n, f S < 256) {S : ℕ} (hS : S < n) : lane (enc n f) S = f S :=
  lane_enc h hS

theorem pmin_eq (hf : ∀ S < 2 ^ m, f S ≤ 127) (hg : ∀ S < 2 ^ m, g S ≤ 128) :
    pmin (ones m) (enc (2 ^ m) f) (enc (2 ^ m) g) = enc (2 ^ m) fun S => min (f S) (g S) := by
  rw [ones_eq]; exact enc_min hf hg

theorem swap_eq (hf : ∀ S < 2 ^ m, f S < 256) (hj : j < m) :
    swap m j (enc (2 ^ m) f) = enc (2 ^ m) fun S => f (S ^^^ 2 ^ j) := by
  have h : ∀ X, swap m j X = ((X &&& msk m j) <<< (8 * 2 ^ j)) + (X >>> (8 * 2 ^ j) &&& msk m j) :=
    fun _ => rfl
  rw [h, msk_eq hj]; exact enc_swap hf hj

theorem add_const (c : ℕ) : enc (2 ^ m) f + c * ones m = enc (2 ^ m) fun S => f S + c := by
  rw [ones_eq, mul_comm, enc_mul, enc_add]
  exact enc_congr fun S _ => by rw [one_mul]

theorem two_pow_sub_one_xor (k : ℕ) : 2 ^ k ^^^ (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one]
  rcases lt_trichotomy i k with h | rfl | h
  · simp [h, show ¬ k = i by omega, show i < k + 1 by omega]
  · simp
  · simp [show ¬ k = i by omega, show ¬ i < k by omega, show ¬ i < k + 1 by omega]

theorem rev_eq (hf : ∀ S < 2 ^ m, f S < 256) :
    rev m (enc (2 ^ m) f) = enc (2 ^ m) fun S => f (S ^^^ (2 ^ m - 1)) := by
  have key : ∀ k ≤ m, (Nat.rec (enc (2 ^ m) f) (fun j Y => swap m j Y) k : ℕ) =
      enc (2 ^ m) fun S => f (S ^^^ (2 ^ k - 1)) := by
    intro k
    induction k with
    | zero => intro _; exact enc_congr fun S _ => by simp
    | succ k ih =>
      intro hk
      have hb : ∀ S < 2 ^ m, f (S ^^^ (2 ^ k - 1)) < 256 := fun S hS =>
        hf _ (Nat.xor_lt_two_pow hS (lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num))
          (Nat.pow_le_pow_right (by norm_num) (by omega))))
      show swap m k (Nat.rec (enc (2 ^ m) f) (fun j Y => swap m j Y) k) = _
      rw [ih (by omega), swap_eq hb (by omega)]
      exact enc_congr fun S _ => by rw [Nat.xor_assoc, two_pow_sub_one_xor]
  exact key m le_rfl

theorem testBit_add_pow {S : ℕ} (hS : S < 2 ^ m) (i : ℕ) :
    (S + 2 ^ m).testBit i = (S.testBit i || decide (i = m)) := by
  have h : S.testBit m = false := Nat.testBit_lt_two_pow hS
  rw [← xor_two_pow_of_testBit_false h]
  by_cases hi : i = m
  · subst hi; rw [testBit_xor_two_pow_self, h]; simp
  · rw [testBit_xor_two_pow_ne hi]; simp [hi]

theorem pcr_eq (r m : ℕ) :
    pcr r m = enc (2 ^ m) fun S => cnt m fun i => r.testBit i && S.testBit i := by
  induction m with
  | zero => simp [enc, cnt, pcr]
  | succ m ih =>
    have h : pcr r (m + 1) = pcr r m + (pcr r m + bit r m * ones m) <<< (8 * 2 ^ m) := rfl
    rw [h, ih, add_const, bit_eq]
    refine enc_join (fun S hS => ?_) fun S hS => ?_
    · rw [cnt_succ, Nat.testBit_lt_two_pow hS]; simp
    · rw [cnt_succ, testBit_add_pow hS]
      congr 1
      · exact cnt_congr fun i hi => by rw [testBit_add_pow hS]; simp [show i ≠ m by omega]
      · simp

/-! ### Lists of tables -/

/-- Table `y`: how many elements of `S` beat `y`, plus 113 if `y` is not in `S`. -/
def ctab (b : ℕ → ℕ → Bool) (m y S : ℕ) : ℕ :=
  (if S.testBit y then 0 else 113) + cnt m fun i => S.testBit i && b i y

theorem kos_eq (m r : ℕ) (t : ℕ → ℕ → ℕ) (k y : ℕ) :
    kos m r ((List.range' y k).map fun i => enc (2 ^ m) (t i)) y =
      (List.range' y k).map fun i => enc (2 ^ m) fun S => t i S + (!r.testBit i).toNat := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons, ← ih, ← nbit_eq, ← add_const]; rfl

theorem zipC_eq (m : ℕ) (u v : ℕ → ℕ) (last : List ℕ) (k y : ℕ) :
    zipC m ((List.range' y k).map u) ((List.range' y k).map v) last =
      ((List.range' y k).map fun i => u i + v i <<< (8 * 2 ^ m)) ++ last := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons, List.map_cons, List.cons_append, ← ih]; rfl

theorem sweep_inv (P : ℕ → Prop) (m : ℕ) (K : ℕ → ℕ) (k y : ℕ)
    (step : ∀ i X, y ≤ i → i < y + k → P X →
      P (pmin (ones m) X ((X &&& msk m i) <<< (8 * 2 ^ i) + K i))) :
    ∀ X, P X → P (sweep m ((List.range' y k).map K) y X) := by
  induction k generalizing y with
  | zero => exact fun X h => h
  | succ k ih =>
    intro X h
    rw [List.range'_succ, List.map_cons]
    exact ih (y + 1) (fun i X h1 h2 => step i X (by omega) (by omega)) _
      (step y X le_rfl (by omega) h)

theorem sweeps_inv (P : ℕ → Prop) (m : ℕ) (K : List ℕ) (h : ∀ X, P X → P (sweep m K 0 X))
    (R X : ℕ) (hX : P X) : P (sweeps m K R X) := by
  induction R with
  | zero => exact hX
  | succ R ih => exact h _ ih

/-! ### The invariant -/

/-- The tables of the first `m` vertices of the tournament `b`. -/
structure Inv (b : ℕ → ℕ → Bool) (m F E : ℕ) (C : List ℕ) : Prop where
  f : ∃ f, F = enc (2 ^ m) f ∧ ∀ S < 2 ^ m, Ord b S (f S)
  e : E = enc (2 ^ m) (cross b m)
  c : C = (List.range' 0 m).map fun y => enc (2 ^ m) (ctab b m y)

theorem Inv.zero (b : ℕ → ℕ → Bool) : Inv b 0 0 0 [] :=
  ⟨⟨fun _ => 0, by simp [enc], fun S hS => by
    obtain rfl : S = 0 := by simpa using hS
    exact Ord.zero b⟩, by simp [enc, cross], rfl⟩

variable {S r F E : ℕ} {C : List ℕ}

theorem cross_succ_low (hS : S < 2 ^ m) :
    cross b (m + 1) S = cross b m S + cnt m fun x => S.testBit x && b m x := by
  have h : S.testBit m = false := Nat.testBit_lt_two_pow hS
  have e : (cnt m fun x => S.testBit x && b m x) =
    ∑ x ∈ range m, (S.testBit x && b m x).toNat := rfl
  rw [cross, sum_range_succ, h, cross, e, ← sum_add_distrib]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cnt_succ, h]
  cases S.testBit x <;> simp

theorem cross_succ_high (hS : S < 2 ^ m) :
    cross b (m + 1) (S + 2 ^ m) = cross b m S + cnt m fun i => !S.testBit i && b i m := by
  have h : (S + 2 ^ m).testBit m = true := by rw [testBit_add_pow hS]; simp
  have h' : ∀ i < m, (S + 2 ^ m).testBit i = S.testBit i := fun i hi => by
    rw [testBit_add_pow hS]; simp [show i ≠ m by omega]
  have e : ∀ x, (cnt (m + 1) fun i => !(S + 2 ^ m).testBit i && b i x) =
      cnt m fun i => !S.testBit i && b i x := fun x => by
    rw [cnt_succ, h]
    simp only [Bool.not_true, Bool.false_and, Bool.toNat_false, add_zero]
    exact cnt_congr fun i hi => by rw [h' i hi]
  rw [cross, sum_range_succ, h, cross]
  simp only [↓reduceIte, e]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by rw [h' x (mem_range.1 hx)]

theorem ctab_low (y : ℕ) (hS : S < 2 ^ m) : ctab b (m + 1) y S = ctab b m y S := by
  rw [ctab, ctab, cnt_succ, Nat.testBit_lt_two_pow hS]; simp

theorem ctab_high (y : ℕ) (hy : y < m) (hS : S < 2 ^ m) :
    ctab b (m + 1) y (S + 2 ^ m) = ctab b m y S + (b m y).toNat := by
  have h' : ∀ i < m, (S + 2 ^ m).testBit i = S.testBit i := fun i hi => by
    rw [testBit_add_pow hS]; simp [show i ≠ m by omega]
  have h : (S + 2 ^ m).testBit m = true := by rw [testBit_add_pow hS]; simp
  rw [ctab, ctab, cnt_succ, h, h' y hy, cnt_congr fun i hi => by rw [h' i hi], Bool.true_and]
  omega

/-- One step of an improvement round (the vertex `y` is put first where this is better) keeps the
property "byte `S` belongs to an order of `S` and the new vertex". -/
theorem step_inv (hb : Tour b) (hm : m ≤ 14) {y : ℕ} (hy : y < m) {X : ℕ}
    (hX : ∃ g, X = enc (2 ^ m) g ∧ ∀ S < 2 ^ m, Ord b (S ^^^ 2 ^ m) (g S)) :
    ∃ g, pmin (ones m) X ((X &&& msk m y) <<< (8 * 2 ^ y) +
        enc (2 ^ m) fun S => ctab b m y S + (b m y).toNat) = enc (2 ^ m) g ∧
      ∀ S < 2 ^ m, Ord b (S ^^^ 2 ^ m) (g S) := by
  obtain ⟨g, rfl, hg⟩ := hX
  have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have hlt : ∀ S < 2 ^ m, S ^^^ 2 ^ m < 2 ^ (m + 1) := fun S hS =>
    xor_two_pow_lt (by omega) (by omega)
  have hg' : ∀ S < 2 ^ m, g S ≤ 105 := fun S hS => by
    have h1 := (hg S hS).le (hlt S hS)
    have h2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    have h3 : m * m ≤ 14 * m := Nat.mul_le_mul_right _ hm
    omega
  have hc : ∀ S, ctab b m y S + (b m y).toNat ≤ 128 := fun S => by
    have h1 := cnt_le m fun i => S.testBit i && b i y
    have h2 := (b m y).toNat_le
    rw [ctab]; split_ifs <;> omega
  have hc' : ∀ S, S.testBit y = true → ctab b m y S + (b m y).toNat ≤ 15 := fun S hS => by
    have h1 := cnt_le m fun i => S.testBit i && b i y
    have h2 := (b m y).toNat_le
    rw [ctab, hS]; simp only [↓reduceIte]; omega
  rw [msk_eq hy, enc_and_msk (fun S hS => by have := hg' S hS; omega),
    enc_up (fun S hS => by have := hg' S hS; omega) hy, enc_add,
    pmin_eq (fun S hS => by have := hg' S hS; omega) fun S hS => by
      by_cases h : S.testBit y = true
      · have h1 := hc' S h
        have h2 := hg' _ (xor_two_pow_lt hS hy)
        simp only [h, ↓reduceIte]; omega
      · have h1 := hc S
        simp only [h]; simpa using h1]
  refine ⟨_, rfl, fun S hS => ?_⟩
  rcases le_total (g S) ((if S.testBit y = true then g (S ^^^ 2 ^ y) else 0) +
    (ctab b m y S + (b m y).toNat)) with h | h
  · rw [min_eq_left h]; exact hg S hS
  · rw [min_eq_right h]
    have h1 := hg' S hS
    have hSy : S.testBit y = true := by
      by_contra hSy
      simp only [hSy, ↓reduceIte, ctab] at h
      omega
    have hSm : S.testBit m = false := Nat.testBit_lt_two_pow hS
    have hS' := xor_two_pow_lt hS hy
    have h2 : (S ^^^ 2 ^ y ^^^ 2 ^ m).testBit y = false := by
      rw [testBit_xor_two_pow_ne (by omega), testBit_xor_two_pow_self, hSy]; rfl
    have h3 := (hg _ hS').cons (hlt _ hS') h2
    have h4 : S ^^^ 2 ^ y ^^^ 2 ^ m ^^^ 2 ^ y = S ^^^ 2 ^ m := by
      rw [Nat.xor_assoc S, Nat.xor_comm (2 ^ y), ← Nat.xor_assoc, xor_two_pow_cancel]
    have h5 : (cnt (m + 1) fun i => (S ^^^ 2 ^ y ^^^ 2 ^ m).testBit i && b i y) =
        (cnt m fun i => S.testBit i && b i y) + (b m y).toNat := by
      rw [cnt_succ, testBit_xor_two_pow_self, testBit_xor_two_pow_ne (by omega : m ≠ y), hSm]
      congr 1
      refine cnt_congr fun i hi => ?_
      rw [testBit_xor_two_pow_ne (by omega)]
      by_cases hiy : i = y
      · subst hiy; rw [hb.irrefl]; simp
      · rw [testBit_xor_two_pow_ne hiy]
    rw [h4, h5] at h3
    convert h3 using 1
    simp only [hSy, ↓reduceIte, ctab]
    omega

/-- Adding the vertex `m`, which is beaten by the vertices of the mask `r`. -/
theorem Inv.new (hb : Tour b) (h : Inv b m F E C) (hm : m ≤ 14)
    (hr : ∀ i < m, r.testBit i = b i m) (R : ℕ) :
    Inv b (m + 1) (newF R m r F C) (newE m r E) (newC m r C) := by
  obtain ⟨⟨f, rfl, hf⟩, rfl, rfl⟩ := h
  have hr' : ∀ i < m, (!r.testBit i) = b m i := fun i hi => by
    rw [hr i hi, hb.anti m i (by omega)]
  have hK : kos m r ((List.range' 0 m).map fun y => enc (2 ^ m) (ctab b m y)) 0 =
      (List.range' 0 m).map fun y => enc (2 ^ m) fun S => ctab b m y S + (b m y).toNat := by
    rw [kos_eq]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range'_1] at hi
    simp only [hr' i (by omega)]
  have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- the table of orders
    have hG : ∃ g, newG R m r (enc (2 ^ m) f)
        ((List.range' 0 m).map fun y => enc (2 ^ m) (ctab b m y)) =
          enc (2 ^ m) g ∧ ∀ S < 2 ^ m, Ord b (S ^^^ 2 ^ m) (g S) := by
      have e : newG R m r (enc (2 ^ m) f)
          ((List.range' 0 m).map fun y => enc (2 ^ m) (ctab b m y)) =
        sweeps m (kos m r ((List.range' 0 m).map fun y => enc (2 ^ m) (ctab b m y)) 0) R
          (enc (2 ^ m) f + pcr r m) := rfl
      rw [e, hK]
      have hs := sweep_inv
        (fun X => ∃ g, X = enc (2 ^ m) g ∧ ∀ S < 2 ^ m, Ord b (S ^^^ 2 ^ m) (g S)) m
        (fun y => enc (2 ^ m) fun S => ctab b m y S + (b m y).toNat) m 0
        fun i X _ hi hX => step_inv hb hm (by omega) hX
      refine sweeps_inv _ m _ hs R _ ?_
      rw [pcr_eq, enc_add]
      refine ⟨_, rfl, fun S hS => ?_⟩
      have h1 := (hf S hS).cons hS (Nat.testBit_lt_two_pow hS)
      convert h1 using 1
      rw [add_comm]
      congr 1
      exact cnt_congr fun i hi => by rw [hr i hi, Bool.and_comm]
    obtain ⟨g, hg, hg'⟩ := hG
    have e : ∀ C, newF R m r (enc (2 ^ m) f) C =
        enc (2 ^ m) f + newG R m r (enc (2 ^ m) f) C <<< (8 * 2 ^ m) := fun _ => rfl
    refine ⟨fun S => if S.testBit m then g (S ^^^ 2 ^ m) else f S, ?_, fun S hS => ?_⟩
    · rw [e, hg]
      refine enc_join (fun S hS => ?_) fun S hS => ?_
      · rw [Nat.testBit_lt_two_pow hS]; simp
      · rw [← xor_two_pow_of_testBit_false (Nat.testBit_lt_two_pow hS), testBit_xor_two_pow_self,
          Nat.testBit_lt_two_pow hS, xor_two_pow_cancel]; simp
    · beta_reduce
      by_cases h : S.testBit m = true
      · have h1 := sub_two_pow_of_testBit_true h
        have h2 := hg' (S ^^^ 2 ^ m) (by omega)
        rw [xor_two_pow_cancel] at h2
        rw [h]; exact h2
      · have h1 : S.testBit m = false := by simpa using h
        have h2 := mod_lt_of_testBit_false h1
        rw [Nat.mod_eq_of_lt hS] at h2
        rw [h1]; exact hf S h2
  · -- the table of arcs between the parts
    have e : ∀ E, newE m r E = (E + pcr (2 ^ m - 1) m - pcr r m) +
        (E + lane (pcr r m) (2 ^ m - 1) * ones m - pcr r m) <<< (8 * 2 ^ m) := fun _ => rfl
    have e1 : (cnt m fun i => r.testBit i && (2 ^ m - 1).testBit i) = cnt m r.testBit :=
      cnt_congr fun i hi => by rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
    have e2 : ∀ S : ℕ, (cnt m fun i => (2 ^ m - 1).testBit i && S.testBit i) = cnt m S.testBit :=
      fun S => cnt_congr fun i hi => by
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]
    have e3 : ∀ S : ℕ, (cnt m fun x => S.testBit x && b m x) +
        (cnt m fun i => r.testBit i && S.testBit i) = cnt m S.testBit := fun S => by
      rw [cnt_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hr' i (mem_range.1 hi)]
      cases S.testBit i <;> cases r.testBit i <;> rfl
    have e4 : ∀ S : ℕ, (cnt m fun i => !S.testBit i && b i m) +
        (cnt m fun i => r.testBit i && S.testBit i) = cnt m r.testBit := fun S => by
      rw [cnt_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hr i (mem_range.1 hi)]
      cases S.testBit i <;> cases r.testBit i <;> rfl
    rw [e, pcr_eq, pcr_eq, lane_eq (fun S _ => by
      have := cnt_le m fun i => r.testBit i && S.testBit i
      omega) (Nat.sub_lt (by positivity) (by norm_num)), e1, add_const, enc_add,
      enc_sub fun S _ => by rw [e2, ← e3 S]; omega, enc_sub fun S _ => by rw [← e4 S]; omega]
    refine enc_join (fun S hS => ?_) fun S hS => ?_
    · rw [cross_succ_low hS, e2, ← e3 S]; omega
    · rw [cross_succ_high hS, ← e4 S]; omega
  · -- the lists of tables
    have e : ∀ C, newC m r C = zipC m C (kos m r C 0)
        [(pcr r m + 113 * ones m) + pcr r m <<< (8 * 2 ^ m)] := fun _ => rfl
    rw [e, hK, zipC_eq, List.range'_1_concat, List.map_append]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range'_1] at hi
      exact enc_join (fun S hS => ctab_low i hS) fun S hS => ctab_high i (by omega) hS
    · rw [List.map_cons, List.map_nil, zero_add, pcr_eq, add_const]
      congr 1
      have e5 : ∀ S : ℕ, (cnt m fun i => r.testBit i && S.testBit i) =
          cnt m fun i => S.testBit i && b i m :=
        fun S => cnt_congr fun i hi => by rw [hr i hi, Bool.and_comm]
      refine enc_join (fun S hS => ?_) fun S hS => ?_
      · rw [ctab_low _ hS, ctab, Nat.testBit_lt_two_pow hS, e5]
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have h1 : ∀ i < m, (S + 2 ^ m).testBit i = S.testBit i := fun i hi => by
          rw [testBit_add_pow hS]; simp [show i ≠ m by omega]
        have h2 : (S + 2 ^ m).testBit m = true := by rw [testBit_add_pow hS]; simp
        rw [ctab, cnt_succ, h2, hb.irrefl, cnt_congr fun i hi => by rw [h1 i hi], e5]
        simp

end Slater
