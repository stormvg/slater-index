module

public import Slater.Halves
public import Slater.Data
public import Mathlib.Tactic.IntervalCases

/-!
# The lists of small tournaments are complete

The kernel checks the certificates in `Slater.Data`, and that the tournaments in `reps k a` have
index at most `a`.
-/

@[expose] public section

namespace Slater

/-- The table of `c` ends with a number that is at most `a`, for all codes `c` in `l`. -/
noncomputable def indexOK (q a : ℕ) (l : List ℕ) : Bool :=
  List.rec true (fun c _ ih => Nat.ble (lane (buildF q c q).1
    (Nat.sub (Nat.pow (nat_lit 2) q) (nat_lit 1))) a && ih) l

theorem indexOK_sound {q a : ℕ} (hq : q ≤ 7) {l : List ℕ} (h : indexOK q a l = true) :
    ∀ c ∈ l, ∃ x ≤ a, Ord (arc c) (2 ^ q - 1) x := by
  induction l with
  | nil => intro c hc; exact absurd hc List.not_mem_nil
  | cons c l ih =>
    have e : indexOK q a (c :: l) =
      (Nat.ble (lane (buildF q c q).1 (2 ^ q - 1)) a && indexOK q a l) := rfl
    rw [e, Bool.and_eq_true, Nat.ble_eq] at h
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | h1
    · have h2 := buildF_inv (tour_arc c') q c' q (by omega) fun j _ i hi => testBit_row hi
      obtain ⟨f, hf, hf'⟩ := h2.lane_le (by omega)
      refine ⟨f (2 ^ q - 1), ?_, (hf' _ (pow_sub_one_lt q)).1⟩
      rw [hf, lane_eq (fun S hS => by have := (hf' S hS).2; omega) (pow_sub_one_lt q)] at h
      exact h.1
    · exact ih h.2 c' h1

theorem complete1 : Complete 1 (upTo (reps 1) 0) :=
  Complete.next (f := reps 0) (n := 0) (g := certs 0) complete_zero (by decide +kernel)
    (by decide +kernel)

theorem complete2 : Complete 2 (upTo (reps 2) 0) :=
  complete1.next (g := certs 1) (by decide +kernel) (by decide +kernel)

theorem complete3 : Complete 3 (upTo (reps 3) 1) :=
  complete2.next (g := certs 2) (by decide +kernel) (by decide +kernel)

theorem complete4 : Complete 4 (upTo (reps 4) 1) :=
  complete3.next (g := certs 3) (by decide +kernel) (by decide +kernel)

theorem complete5 : Complete 5 (upTo (reps 5) 3) :=
  complete4.next (g := certs 4) (by decide +kernel) (by decide +kernel)

theorem complete6 : Complete 6 (upTo (reps 6) 4) :=
  complete5.next (g := certs 5) (by decide +kernel) (by decide +kernel)

/-- The extensions of the tournaments with six vertices and index `a`. -/
abbrev Step7 (a : ℕ) : Prop :=
  stepsOK 6 (pack (upTo (reps 7) 7)) (upTo (reps 7) 7).length (reps 6 a) (certs 6 a) = true

theorem step7_0 : Step7 0 := by decide +kernel
theorem step7_1 : Step7 1 := by decide +kernel
theorem step7_2 : Step7 2 := by decide +kernel
theorem step7_3 : Step7 3 := by decide +kernel
theorem step7_4 : Step7 4 := by decide +kernel

theorem complete7 : Complete 7 (upTo (reps 7) 7) :=
  complete6.next (g := certs 6) (by decide +kernel) fun a ha => by
    interval_cases a
    exacts [step7_0, step7_1, step7_2, step7_3, step7_4]

theorem lists1 : Lists 1 0 (reps 1) :=
  ⟨complete1, fun a ha => indexOK_sound (by norm_num) (by revert a; decide +kernel)⟩

theorem lists2 : Lists 2 0 (reps 2) :=
  ⟨complete2, fun a ha => indexOK_sound (by norm_num) (by revert a; decide +kernel)⟩

theorem lists3 : Lists 3 1 (reps 3) :=
  ⟨complete3, fun a ha => indexOK_sound (by norm_num) (by revert a; decide +kernel)⟩

theorem lists4 : Lists 4 1 (reps 4) :=
  ⟨complete4, fun a ha => indexOK_sound (by norm_num) (by revert a; decide +kernel)⟩

theorem lists5 : Lists 5 3 (reps 5) :=
  ⟨complete5, fun a ha => indexOK_sound (by norm_num) (by revert a; decide +kernel)⟩

theorem lists6 : Lists 6 4 (reps 6) :=
  ⟨complete6, fun a ha => indexOK_sound (by norm_num) (by revert a; decide +kernel)⟩

theorem lists7 : Lists 7 7 (reps 7) :=
  ⟨complete7, fun a ha => indexOK_sound (by norm_num) (by revert a; decide +kernel)⟩

end Slater
