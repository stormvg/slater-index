module

public import Slater.Relabel

/-!
# Tournaments with a large index

For a given tournament the table of the checker is exact as soon as it does not change any more
when a vertex is put first.  This is checked by the kernel for one tournament with `n` vertices for
each odd `n ≤ 15`, and for the same tournaments without their last vertex.
-/

@[expose] public section

namespace Slater

open Finset

variable {n c v : ℕ} {b : ℕ → ℕ → Bool} {f : ℕ → ℕ}

/-- Putting any vertex first does not improve an entry of the table `F`. -/
noncomputable def fixedOK (n F : ℕ) (C : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun c _ ih y =>
    Nat.beq (pmin (ones n) F (Nat.add (Nat.shiftLeft (Nat.land F (msk n y)) (sh y)) c)) F &&
      ih (Nat.succ y)) C

/-- Every order of the tournament with code `c` has at least `v` backward arcs. -/
noncomputable def lowerOK (n c v : ℕ) : Bool :=
  (fun s => fixedOK n s.1 s.2.2 (nat_lit 0) && (Nat.beq (lane s.1 (nat_lit 0)) (nat_lit 0) &&
    Nat.ble v (lane s.1 (Nat.sub (Nat.pow (nat_lit 2) n) (nat_lit 1))))) (buildF n c n)

theorem fixedOK_sound (hn : n ≤ 15) (hf : ∀ S < 2 ^ n, f S ≤ 105) (k y : ℕ) (hy : y + k ≤ n)
    (h : fixedOK n (enc (2 ^ n) f)
      ((List.range' y k).map fun i => enc (2 ^ n) (ctab b n i)) y = true) :
    ∀ i, y ≤ i → i < y + k → ∀ S < 2 ^ n, S.testBit i = true →
      f S ≤ f (S ^^^ 2 ^ i) + cnt n fun x => S.testBit x && b x i := by
  induction k generalizing y with
  | zero => intro i h1 h2; omega
  | succ k ih =>
    have e : ∀ F c C y, fixedOK n F (c :: C) y =
      (Nat.beq (pmin (ones n) F ((F &&& msk n y) <<< (8 * 2 ^ y) + c)) F &&
        fixedOK n F C (y + 1)) :=
      fun _ _ _ _ => rfl
    rw [List.range'_succ, List.map_cons, e, Bool.and_eq_true, Nat.beq_eq] at h
    intro i h1 h2 S hS hSi
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · have h3 := h.1
      have hy : y < n := by omega
      have hc : ∀ S, ctab b n y S ≤ 128 := fun S => by
        have h1 := cnt_le n fun i => S.testBit i && b i y
        rw [ctab]; split_ifs <;> omega
      rw [msk_eq hy, enc_and_msk (fun S hS => by have := hf S hS; omega),
        enc_up (fun S hS => by have := hf S hS; omega) hy, enc_add,
        pmin_eq (fun S hS => by have := hf S hS; omega) fun S hS => by
          by_cases h : S.testBit y = true
          · have h1 := cnt_le n fun i => S.testBit i && b i y
            have h2 := hf _ (xor_two_pow_lt hS hy)
            simp only [h, ↓reduceIte, ctab]; omega
          · have h1 := hc S
            simp only [h]; simpa using h1] at h3
      have h4 := congrArg (fun X => lane X S) h3
      beta_reduce at h4
      rw [lane_eq (fun S hS => (min_le_left _ _).trans_lt (by have := hf S hS; omega)) hS,
        lane_eq (fun S hS => by have := hf S hS; omega) hS] at h4
      simp only [hSi, ↓reduceIte, ctab, zero_add] at h4
      exact h4 ▸ min_le_right _ _
    · exact ih (y + 1) (by omega) h.2 i h1 (by omega) S hS hSi

theorem lower_of_table (hb : Tour b) (h0 : f 0 = 0)
    (h : ∀ i < n, ∀ S < 2 ^ n, S.testBit i = true →
      f S ≤ f (S ^^^ 2 ^ i) + cnt n fun x => S.testBit x && b x i) (l : List ℕ) :
    ∀ S < 2 ^ n, Enum l S → f S ≤ cost b l := by
  induction l with
  | nil =>
    intro S _ hl
    obtain rfl : S = 0 := Nat.eq_of_testBit_eq fun i => by
      have := hl.2 i
      simpa using this
    exact h0.le
  | cons y l ih =>
    intro S hS hl
    have hy : S.testBit y = true := (hl.2 y).1 List.mem_cons_self
    have hyn := lt_of_testBit hS hy
    have hyl := (List.nodup_cons.1 hl.1).1
    have hS' := xor_two_pow_lt hS hyn
    have hl' : Enum l (S ^^^ 2 ^ y) := ⟨(List.nodup_cons.1 hl.1).2, fun i => by
      by_cases hi : i = y
      · subst hi; rw [testBit_xor_two_pow_self, hy]; simpa using hyl
      · rw [testBit_xor_two_pow_ne hi, ← hl.2, List.mem_cons]; simp [hi]⟩
    have h1 := h y hyn S hS hy
    have h2 := ih _ hS' hl'
    rw [cost, countP_enum hl' hS']
    have h3 : (cnt n fun i => (S ^^^ 2 ^ y).testBit i && b i y) =
        cnt n fun i => S.testBit i && b i y := cnt_congr fun i _ => by
      by_cases hi : i = y
      · subst hi; rw [hb.irrefl]; simp
      · rw [testBit_xor_two_pow_ne hi]
    omega

theorem lowerOK_sound (hn : n ≤ 15) (h : lowerOK n c v = true) {l : List ℕ}
    (hl : Enum l (2 ^ n - 1)) : v ≤ cost (arc c) l := by
  have h1 := buildF_inv (tour_arc c) n c n hn fun j _ i hi => testBit_row hi
  obtain ⟨f, hf, hf'⟩ := h1.lane_le hn
  have e : lowerOK n c v = (fixedOK n (buildF n c n).1 (buildF n c n).2.2 0 &&
    (Nat.beq (lane (buildF n c n).1 0) 0 && Nat.ble v (lane (buildF n c n).1 (2 ^ n - 1)))) := rfl
  rw [e, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, hf, h1.c,
    lane_eq (fun S hS => by have := (hf' S hS).2; omega) (by positivity),
    lane_eq (fun S hS => by have := (hf' S hS).2; omega) (Nat.sub_lt (by positivity) (by norm_num))]
    at h
  have h2 := fixedOK_sound hn (fun S hS => (hf' S hS).2) n 0 (by omega) h.1
  exact h.2.2.trans (lower_of_table (tour_arc c) h.2.1 (fun i hi => h2 i (Nat.zero_le i) (by omega))
    l _ (Nat.sub_lt (by positivity) (by norm_num)) hl)

/-! ### The examples

`lowerOK n c v`: every order of the tournament with `n` vertices and code `c` has at least `v`
backward arcs.  For `n = 3, 5, 7, 9, 11`, `i` beats `j` if `j - i` modulo `n` lies in the set `{1}`,
`{1, 2}`, `{1, 2, 4}`, `{1, 3, 4, 7}`, `{1, 3, 4, 5, 9}`.  For `n = 13` and `n = 15` see
`tools/make_examples.py`.  For even `n` the last vertex of the next example is left out. -/

theorem lower2 : lowerOK 2 0x0 0 = true := by decide +kernel
theorem lower3 : lowerOK 3 0x5 1 = true := by decide +kernel
theorem lower4 : lowerOK 4 0x337 1 = true := by decide +kernel
theorem lower5 : lowerOK 5 0x337 3 = true := by decide +kernel
theorem lower6 : lowerOK 6 0x1a6b77 4 = true := by decide +kernel
theorem lower7 : lowerOK 7 0x1a6b77 7 = true := by decide +kernel
theorem lower8 : lowerOK 8 0xb2b365aed 8 = true := by decide +kernel
theorem lower9 : lowerOK 9 0xb2b365aed 12 = true := by decide +kernel
theorem lower10 : lowerOK 10 0x5c571b8b975eed 15 = true := by decide +kernel
theorem lower11 : lowerOK 11 0x5c571b8b975eed 20 = true := by decide +kernel
theorem lower12 : lowerOK 12 0x381e5ccf93a94950ad75 22 = true := by decide +kernel
theorem lower13 : lowerOK 13 0x381e5ccf93a94950ad75 28 = true := by decide +kernel
theorem lower14 : lowerOK 14 0x3f96d0a688698c2351d1a6b77 31 = true := by decide +kernel
theorem lower15 : lowerOK 15 0x3f96d0a688698c2351d1a6b77 38 = true := by decide +kernel

end Slater
