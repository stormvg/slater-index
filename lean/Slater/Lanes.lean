module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Byte tables packed into natural numbers

`enc n f` is the natural number whose bytes ("lanes") are `f 0, f 1, …, f (n - 1)`.
The kernel of Lean computes with large natural numbers quickly, so one operation on
packed tables treats all lanes at once.  This file proves what the operations used by
the checker do to the lanes.
-/

@[expose] public section

namespace Slater

open Finset

/-- The number with bytes `f 0, …, f (n - 1)`. -/
def enc (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ S ∈ range n, f S * 256 ^ S

variable {n m j k : ℕ} {f g : ℕ → ℕ}

theorem enc_congr (h : ∀ S < n, f S = g S) : enc n f = enc n g :=
  Finset.sum_congr rfl fun S hS => by rw [h S (mem_range.1 hS)]

theorem enc_add : enc n f + enc n g = enc n fun S => f S + g S := by
  simp only [enc, add_mul, sum_add_distrib]

theorem enc_mul (c : ℕ) : enc n f * c = enc n fun S => f S * c := by
  simp only [enc, sum_mul]
  exact Finset.sum_congr rfl fun S _ => by ring

theorem enc_sub (h : ∀ S < n, g S ≤ f S) : enc n f - enc n g = enc n fun S => f S - g S := by
  rw [Nat.sub_eq_iff_eq_add, enc_add]
  · exact enc_congr fun S hS => (Nat.sub_add_cancel (h S hS)).symm
  · exact Finset.sum_le_sum fun S hS => Nat.mul_le_mul_right _ (h S (mem_range.1 hS))

theorem enc_lt (h : ∀ S < n, f S < 256) : enc n f < 256 ^ n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have h1 := ih fun S hS => h S (by omega)
    have h2 : f n + 1 ≤ 256 := h n (by omega)
    calc enc (n + 1) f = enc n f + f n * 256 ^ n := by rw [enc, sum_range_succ, ← enc]
      _ < 256 ^ n + f n * 256 ^ n := by omega
      _ = (f n + 1) * 256 ^ n := by ring
      _ ≤ 256 * 256 ^ n := Nat.mul_le_mul_right _ h2
      _ = 256 ^ (n + 1) := by ring

theorem enc_append (n k : ℕ) (f : ℕ → ℕ) :
    enc (n + k) f = enc n f + enc k (fun S => f (n + S)) * 256 ^ n := by
  simp only [enc, sum_range_add, sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun S _ => by rw [pow_add]; ring

theorem testBit_enc (h : ∀ S < n, f S < 256) (i : ℕ) :
    (enc n f).testBit i = (decide (i / 8 < n) && (f (i / 8)).testBit (i % 8)) := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have h1 : enc n f < 2 ^ (8 * n) := by
      have := enc_lt fun S hS => h S (Nat.lt_succ_of_lt hS)
      rwa [show 256 = 2 ^ 8 by norm_num, ← pow_mul] at this
    have h2 : enc (n + 1) f = 2 ^ (8 * n) * f n + enc n f := by
      rw [enc, sum_range_succ, ← enc, show 256 = 2 ^ 8 by norm_num, ← pow_mul]; ring
    rw [h2, Nat.testBit_two_pow_mul_add _ h1]
    split_ifs with hi
    · rw [ih fun S hS => h S (Nat.lt_succ_of_lt hS)]
      have : i / 8 < n := by omega
      have h3 : i / 8 < n + 1 := by omega
      simp [this, h3]
    · by_cases h3 : i / 8 = n
      · have h4 : i % 8 = i - 8 * n := by omega
        simp [h3, h4]
      · have h4 : ¬ i / 8 < n + 1 := by omega
        have h5 : f n < 2 ^ (i - 8 * n) := lt_of_lt_of_le (h n (by omega))
          (show 2 ^ 8 ≤ _ from Nat.pow_le_pow_right (by norm_num) (by omega))
        simp [h4, Nat.testBit_lt_two_pow h5]

theorem enc_and (hf : ∀ S < n, f S < 256) (hg : ∀ S < n, g S < 256) :
    enc n f &&& enc n g = enc n fun S => f S &&& g S := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_enc hf, testBit_enc hg,
    testBit_enc fun S hS => lt_of_le_of_lt Nat.and_le_left (hf S hS), Nat.testBit_and]
  cases decide (i / 8 < n) <;> simp

/-- Reading one lane. -/
theorem lane_enc (h : ∀ S < n, f S < 256) {S : ℕ} (hS : S < n) :
    (enc n f >>> (8 * S)) % 256 = f S := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 256 = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_enc h]
  by_cases hi : i < 8
  · have h1 : (8 * S + i) / 8 = S := by omega
    have h2 : (8 * S + i) % 8 = i := by omega
    simp [hi, h1, h2, hS]
  · have : f S < 2 ^ i := lt_of_lt_of_le (h S hS)
      (show 2 ^ 8 ≤ _ from Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [hi, Nat.testBit_lt_two_pow this]

/-! ### Exclusive or with a power of two -/

theorem mod_lt_of_testBit_false {S j : ℕ} (h : S.testBit j = false) : S % 2 ^ (j + 1) < 2 ^ j := by
  have h1 : S / 2 ^ j % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    have := of_decide_eq_false h
    omega
  rw [Nat.mod_pow_succ, h1, mul_zero, add_zero]
  exact Nat.mod_lt _ (by positivity)

theorem xor_two_pow_of_testBit_false {S j : ℕ} (h : S.testBit j = false) :
    S ^^^ 2 ^ j = S + 2 ^ j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow, add_comm S]
  rcases lt_trichotomy i j with hi | rfl | hi
  · rw [Nat.testBit_two_pow_add_gt hi]
    simp [show ¬ j = i by omega]
  · rw [Nat.testBit_two_pow_add_eq, h]; simp
  · have hq : (2 ^ j + S) / 2 ^ (j + 1) = S / 2 ^ (j + 1) := by
      have h1 := mod_lt_of_testBit_false h
      have h2 := Nat.div_add_mod S (2 ^ (j + 1))
      have h3 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
      apply Nat.div_eq_of_lt_le
      · calc S / 2 ^ (j + 1) * 2 ^ (j + 1) = 2 ^ (j + 1) * (S / 2 ^ (j + 1)) := mul_comm _ _
          _ ≤ 2 ^ j + S := by omega
      · calc 2 ^ j + S < 2 ^ (j + 1) * (S / 2 ^ (j + 1)) + 2 ^ (j + 1) := by omega
          _ = (S / 2 ^ (j + 1) + 1) * 2 ^ (j + 1) := by ring
    obtain ⟨t, rfl⟩ : ∃ t, i = (j + 1) + t := ⟨i - (j + 1), by omega⟩
    have e : ∀ x : ℕ, x.testBit (j + 1 + t) = (x / 2 ^ (j + 1)).testBit t := fun x => by
      rw [Nat.testBit_div_two_pow]; congr 1; omega
    rw [e, e, hq]
    simp [show ¬ j = j + 1 + t by omega]

theorem sub_two_pow_of_testBit_true {S j : ℕ} (h : S.testBit j = true) :
    2 ^ j ≤ S ∧ S ^^^ 2 ^ j = S - 2 ^ j := by
  have h1 : 2 ^ j ≤ S := Nat.ge_two_pow_of_testBit h
  refine ⟨h1, ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, S = 2 ^ j + r := ⟨S - 2 ^ j, by omega⟩
  have h2 : r.testBit j = false := by
    rw [Nat.testBit_two_pow_add_eq] at h; simpa using h
  rw [Nat.add_sub_cancel_left, add_comm, ← xor_two_pow_of_testBit_false h2, Nat.xor_assoc,
    Nat.xor_self, Nat.xor_zero]

theorem testBit_xor_two_pow_self (S j : ℕ) : (S ^^^ 2 ^ j).testBit j = !S.testBit j := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp

theorem testBit_xor_two_pow_ne {S i j : ℕ} (h : i ≠ j) : (S ^^^ 2 ^ j).testBit i = S.testBit i := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [Ne.symm h]

theorem xor_two_pow_lt {S j m : ℕ} (hS : S < 2 ^ m) (hj : j < m) : S ^^^ 2 ^ j < 2 ^ m :=
  Nat.xor_lt_two_pow hS (Nat.pow_lt_pow_right (by norm_num) hj)

theorem xor_two_pow_cancel (S j : ℕ) : S ^^^ 2 ^ j ^^^ 2 ^ j = S := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-! ### Constants -/

/-- The table with `n` lanes that are all equal to 1. -/
theorem enc_one (n : ℕ) : enc n (fun _ => 1) * 255 = 256 ^ n - 1 := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have h : enc (n + 1) (fun _ => 1) = enc n (fun _ => 1) + 256 ^ n := by
      rw [enc, sum_range_succ, ← enc, one_mul]
    have h1 : 0 < 256 ^ n := by positivity
    rw [h, add_mul, ih, pow_succ]
    omega

theorem xor_two_pow_lt_iff {S j m : ℕ} (hj : j < m) : S ^^^ 2 ^ j < 2 ^ m ↔ S < 2 ^ m :=
  ⟨fun h => by simpa [xor_two_pow_cancel] using xor_two_pow_lt h hj, fun h => xor_two_pow_lt h hj⟩

/-- The part of a table with bit `j` of the lane number clear, moved up by `2 ^ j` lanes. -/
theorem enc_up (hf : ∀ S < 2 ^ m, f S < 256) (hj : j < m) :
    enc (2 ^ m) (fun S => if S.testBit j then 0 else f S) <<< (8 * 2 ^ j) =
      enc (2 ^ m) (fun S => if S.testBit j then f (S ^^^ 2 ^ j) else 0) := by
  have h1 : ∀ S < 2 ^ m, (if S.testBit j then 0 else f S) < 256 := fun S hS => by
    split_ifs; exacts [by norm_num, hf S hS]
  have h2 : ∀ S < 2 ^ m, (if S.testBit j then f (S ^^^ 2 ^ j) else 0) < 256 := fun S hS => by
    split_ifs; exacts [hf _ (xor_two_pow_lt hS hj), by norm_num]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftLeft, testBit_enc h1, testBit_enc h2]
  have e1 : (i - 8 * 2 ^ j) / 8 = i / 8 - 2 ^ j := by omega
  rw [e1]
  cases hb : (i / 8).testBit j
  · -- nothing arrives here
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hi : i ≥ 8 * 2 ^ j
    · have h3 : (i / 8 - 2 ^ j).testBit j = true := by
        have h4 : i / 8 = 2 ^ j + (i / 8 - 2 ^ j) := by omega
        rw [h4, Nat.testBit_two_pow_add_eq] at hb
        simpa using hb
      simp [h3]
    · simp [hi]
  · obtain ⟨h3, h4⟩ := sub_two_pow_of_testBit_true hb
    have h5 : (i / 8 ^^^ 2 ^ j).testBit j = false := by rw [testBit_xor_two_pow_self, hb]; rfl
    have h6 : (i - 8 * 2 ^ j) % 8 = i % 8 := by omega
    have h7 : i ≥ 8 * 2 ^ j := by omega
    have h8 : decide (i / 8 ^^^ 2 ^ j < 2 ^ m) = decide (i / 8 < 2 ^ m) :=
      decide_eq_decide.2 (xor_two_pow_lt_iff hj)
    rw [← h4, h5, h6, h8]
    simp [h7]

/-- `msk m j`: the lanes whose number has bit `j` clear hold 255, the others 0. -/
theorem enc_msk (hj : j < m) :
    enc (2 ^ m) (fun S => if S.testBit j then 0 else 255) =
      (2 ^ (8 * 2 ^ m) - 1) / (2 ^ (8 * 2 ^ j) + 1) := by
  have h1 := enc_up (f := fun _ => 255) (m := m) (j := j) (fun _ _ => by norm_num) hj
  have h2 : enc (2 ^ m) (fun S => if S.testBit j then 0 else 255) * (2 ^ (8 * 2 ^ j) + 1) =
      2 ^ (8 * 2 ^ m) - 1 := by
    rw [mul_add, mul_one, ← Nat.shiftLeft_eq, h1, enc_add, pow_mul, show 2 ^ 8 = 256 by norm_num,
      ← enc_one, enc_mul]
    exact enc_congr fun S _ => by cases S.testBit j <;> rfl
  rw [← h2, Nat.mul_div_cancel _ (by positivity)]

theorem and_255 {x : ℕ} (h : x < 256) : x &&& 255 = x := by
  rw [show 255 = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

/-- Keeping the lanes whose number has bit `j` clear. -/
theorem enc_and_msk (hf : ∀ S < 2 ^ m, f S < 256) :
    enc (2 ^ m) f &&& enc (2 ^ m) (fun S => if S.testBit j then 0 else 255) =
      enc (2 ^ m) (fun S => if S.testBit j then 0 else f S) := by
  rw [enc_and hf fun S _ => by split_ifs <;> norm_num]
  exact enc_congr fun S hS => by
    split_ifs
    · simp
    · exact and_255 (hf S hS)

/-- The part of a table with bit `j` of the lane number set, moved down by `2 ^ j` lanes. -/
theorem enc_down (hf : ∀ S < 2 ^ m, f S < 256) (hj : j < m) :
    enc (2 ^ m) f >>> (8 * 2 ^ j) &&& enc (2 ^ m) (fun S => if S.testBit j then 0 else 255) =
      enc (2 ^ m) (fun S => if S.testBit j then 0 else f (S ^^^ 2 ^ j)) := by
  have h2 : ∀ S < 2 ^ m, (if S.testBit j then 0 else f (S ^^^ 2 ^ j)) < 256 := fun S hS => by
    split_ifs; exacts [by norm_num, hf _ (xor_two_pow_lt hS hj)]
  have h3 : ∀ S < 2 ^ m, (if S.testBit j then 0 else 255) < 256 := fun S _ => by
    split_ifs <;> norm_num
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_enc hf, testBit_enc h2, testBit_enc h3]
  have e1 : (8 * 2 ^ j + i) / 8 = i / 8 + 2 ^ j := by omega
  have e2 : (8 * 2 ^ j + i) % 8 = i % 8 := by omega
  rw [e1, e2]
  cases hb : (i / 8).testBit j
  · have h8 : decide (i / 8 ^^^ 2 ^ j < 2 ^ m) = decide (i / 8 < 2 ^ m) :=
      decide_eq_decide.2 (xor_two_pow_lt_iff hj)
    rw [← xor_two_pow_of_testBit_false hb, h8]
    have h4 : (255).testBit (i % 8) = true := by
      rw [show 255 = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (Nat.mod_lt _ (by norm_num))
    cases decide (i / 8 < 2 ^ m) <;> simp [h4]
  · simp

/-- Exchanging every lane `S` with the lane `S ^^^ 2 ^ j`. -/
theorem enc_swap (hf : ∀ S < 2 ^ m, f S < 256) (hj : j < m) :
    (enc (2 ^ m) f &&& enc (2 ^ m) (fun S => if S.testBit j then 0 else 255)) <<< (8 * 2 ^ j) +
      (enc (2 ^ m) f >>> (8 * 2 ^ j) &&& enc (2 ^ m) (fun S => if S.testBit j then 0 else 255)) =
      enc (2 ^ m) (fun S => f (S ^^^ 2 ^ j)) := by
  rw [enc_and_msk hf, enc_up hf hj, enc_down hf hj, enc_add]
  exact enc_congr fun S _ => by split_ifs <;> simp

/-! ### Halves -/

/-- A table with `2 ^ (m + 1)` lanes is put together from two halves. -/
theorem enc_join {h : ℕ → ℕ} (h0 : ∀ S < 2 ^ m, h S = f S) (h1 : ∀ S < 2 ^ m, h (S + 2 ^ m) = g S) :
    enc (2 ^ m) f + enc (2 ^ m) g <<< (8 * 2 ^ m) = enc (2 ^ (m + 1)) h := by
  rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, enc_append, Nat.shiftLeft_eq, pow_mul,
    show 2 ^ 8 = 256 by norm_num]
  rw [enc_congr fun S hS => (h0 S hS).symm]
  congr 2
  exact enc_congr fun S hS => by rw [add_comm (2 ^ m), h1 S hS]

theorem enc_low (hf : ∀ S < 2 ^ (m + 1), f S < 256) :
    enc (2 ^ (m + 1)) f % 2 ^ (8 * 2 ^ m) = enc (2 ^ m) f := by
  rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, enc_append, pow_mul, show 2 ^ 8 = 256 by norm_num,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
  exact enc_lt fun S hS => hf S (by rw [pow_succ]; omega)

theorem enc_high (hf : ∀ S < 2 ^ (m + 1), f S < 256) :
    enc (2 ^ (m + 1)) f >>> (8 * 2 ^ m) = enc (2 ^ m) (fun S => f (S + 2 ^ m)) := by
  rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, enc_append, Nat.shiftRight_eq_div_pow, pow_mul,
    show 2 ^ 8 = 256 by norm_num, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt,
    zero_add]
  · exact enc_congr fun S _ => by rw [add_comm]
  · exact enc_lt fun S hS => hf S (by rw [pow_succ]; omega)

/-! ### Lanewise minimum -/

theorem testBit_seven {x : ℕ} (h : x < 256) : x.testBit 7 = decide (128 ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
  omega

theorem enc_highbit (hf : ∀ S < n, f S < 256) :
    enc n f >>> 7 &&& enc n (fun _ => 1) = enc n (fun S => if 128 ≤ f S then 1 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_enc hf,
    testBit_enc (f := fun _ => 1) (fun _ _ => by norm_num),
    testBit_enc fun S _ => by split_ifs <;> norm_num]
  by_cases hi : i % 8 = 0
  · have e1 : (7 + i) / 8 = i / 8 := by omega
    have e2 : (7 + i) % 8 = 7 := by omega
    rw [e1, e2, hi]
    by_cases hn : i / 8 < n
    · rw [testBit_seven (hf _ hn)]
      by_cases h : 128 ≤ f (i / 8) <;> simp [hn, h]
    · simp [hn]
  · have h2 : (1).testBit (i % 8) = false := by
      rw [show 1 = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp; omega
    have h3 : (if 128 ≤ f (i / 8) then 1 else 0).testBit (i % 8) = false := by
      split_ifs
      · exact h2
      · simp
    rw [h2, h3]; simp

theorem enc_min (hf : ∀ S < n, f S ≤ 127) (hg : ∀ S < n, g S ≤ 128) :
    let D := enc n f + enc n (fun _ => 1) * 128 - enc n g
    enc n f - (D &&& (D >>> 7 &&& enc n (fun _ => 1)) * 127) =
      enc n (fun S => min (f S) (g S)) := by
  intro D
  have hD : D = enc n fun S => f S + 128 - g S := by
    show enc n f + enc n (fun _ => 1) * 128 - enc n g = _
    rw [enc_mul, enc_add, enc_sub fun S hS => by have := hg S hS; omega]
  have h1 : ∀ S < n, f S + 128 - g S < 256 := fun S hS => by have := hf S hS; omega
  rw [hD, enc_highbit h1, enc_mul, enc_and h1 fun S _ => by split_ifs <;> norm_num]
  have h2 : ∀ S < n, (f S + 128 - g S) &&& ((if 128 ≤ f S + 128 - g S then 1 else 0) * 127) =
      if g S ≤ f S then f S - g S else 0 := fun S hS => by
    have hf' := hf S hS
    have hg' := hg S hS
    by_cases h : g S ≤ f S
    · rw [ite_eq_left (by omega), ite_eq_left h, one_mul, show 127 = 2 ^ 7 - 1 by norm_num,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    · rw [ite_eq_right (by omega), ite_eq_right h]; simp
  rw [enc_congr h2, enc_sub fun S _ => by split_ifs <;> omega]
  exact enc_congr fun S _ => by split_ifs <;> omega

end Slater
