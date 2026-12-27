module

public import Slater.Compute.Halves
public import Slater.Compute.SixA
public import Slater.Compute.SixB
public import Slater.Compute.SixC
public import Slater.Compute.RegularA
public import Slater.Compute.RegularB
public import Slater.Compute.RegularC
public import Slater.Compute.RegularD

/-!
# Fourteen vertices

If a tournament with 14 vertices had index 32 or more, any seven vertices with at most six losses
would form one of the two regular tournaments of index 7, because the inequality and the
computations exclude all other cases (`lows_regular`).  Eight such vertices are then impossible
(`no_eight`), so the vertices fall into seven with at most six losses and seven with at most six
wins, and both halves are regular of index 7.  Four pairs of halves remain, and the kernel refutes
them too (`no_lows`).
-/

@[expose] public section

namespace Slater

open Finset

variable {b : ℕ → ℕ → Bool} {e : Equiv.Perm ℕ}

theorem pairs7_65 : pairsOK 7 32 (reps 7 6) (reps 7 5) = true := by
  have h : ∀ (l₁ l₂ Qs : List ℕ), pairsOK 7 32 l₁ Qs = true → pairsOK 7 32 l₂ Qs = true →
      pairsOK 7 32 (l₁ ++ l₂) Qs = true := fun l₁ l₂ Qs h1 h2 => by
    induction l₁ with
    | nil => exact h2
    | cons P l₁ ih =>
      have e : ∀ Ps, pairsOK 7 32 (P :: Ps) Qs = (List.rec true
        (fun Q _ ih' => refute 7 32 P Q 0 (2 ^ 7) && ih') Qs && pairsOK 7 32 Ps Qs) := fun _ => rfl
      rw [e, Bool.and_eq_true] at h1
      rw [List.cons_append, e, h1.1, ih h1.2]; rfl
  have h1 := h _ _ _ pairs7_65A (h _ _ _ pairs7_65B pairs7_65C)
  have e : (reps 7 6).take 3 ++ (((reps 7 6).drop 3).take 3 ++ (reps 7 6).drop 6) = reps 7 6 := by
    decide +kernel
  rwa [e] at h1

/-- Low vertices form a regular half. -/
theorem lows_regular (hb : Tour b) (bad : Bad (7 + 7) 32 b) (he : Lows 7 b e) :
    ∃ c ∈ reps 7 7, ∃ σ, Rel 7 σ ∧
      ∀ i < 7, ∀ j < 7, arc c i j = b (e (7 + σ i)) (e (7 + σ j)) := by
  obtain ⟨a, ha, P, hP, a', ha', Q, hQ, σ, hσ, h1, h2, h3⟩ :=
    he.codes hb le_rfl (by norm_num) bad lists7
  have h4 : a = 7 := by
    by_contra h5
    have h6 : pairsOK 7 32 (reps 7 a) (reps 7 a') = true := by
      interval_cases a <;> interval_cases a' <;> first
        | omega
        | with_reducible exact pairs7_47
        | with_reducible exact pairs7_56
        | with_reducible exact pairs7_57
        | with_reducible exact pairs7_65
        | with_reducible exact pairs7_66
        | with_reducible exact pairs7_67
    rw [pairsOK_sound h6 P hP Q hQ] at h3
    exact absurd h3 (by simp)
  subst h4
  exact ⟨P, hP, σ, hσ, h1⟩

theorem regular_losses : ∀ c ∈ reps 7 7, ∀ j < 7, cnt 7 (fun i => arc c i j) = 3 := by
  decide +kernel

/-- The last vertex loses three times in its half. -/
theorem Lows.three (hb : Tour b) (bad : Bad (7 + 7) 32 b) (he : Lows 7 b e) :
    cnt 7 (fun i => b (e (7 + i)) (e 13)) = 3 := by
  obtain ⟨c, hc, σ, hσ, h⟩ := lows_regular hb bad he
  have h1 : σ (σ.symm 6) = 6 := σ.apply_symm_apply 6
  have h2 : σ.symm 6 < 7 := (hσ.lt _).1 (by rw [h1]; norm_num)
  rw [← regular_losses c hc _ h2, ← cnt_rel hσ]
  exact (cnt_congr fun i hi => by rw [h i hi _ h2, h1]).symm

/-- There are not eight vertices with at most six losses. -/
theorem no_eight (hb : Tour b) (bad : Bad (7 + 7) 32 b) (he : Rel (7 + 7) e)
    (h : ∀ i, 6 ≤ i → i < 14 → (cnt (7 + 7) fun x => b x (e i)) ≤ 6) : False := by
  have h0 : Lows 7 b e := ⟨he, fun i hi => h (7 + i) (by omega) (by omega)⟩
  have h1 := h0.three hb bad
  have key : ∀ j < 6, b (e (7 + j)) (e 13) = b (e 6) (e 13) := fun j hj => by
    have h2 : Lows 7 b ((Equiv.swap 6 (7 + j)).trans e) := by
      refine ⟨he.comp (rel_swap (by omega) (by omega)), fun i hi => ?_⟩
      rw [Equiv.trans_apply]
      by_cases h3 : i = j
      · rw [h3, Equiv.swap_apply_right]; exact h 6 le_rfl (by omega)
      · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        exact h (7 + i) (by omega) (by omega)
    have h3 := h2.three hb bad
    have h4 : ∀ i, (Equiv.swap 6 (7 + j)).trans e (7 + i) = if i = j then e 6 else e (7 + i) :=
      fun i => by
        rw [Equiv.trans_apply]
        by_cases h5 : i = j
        · rw [h5, Equiv.swap_apply_right, ite_eq_left rfl]
        · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), ite_eq_right h5]
    have h5 : (Equiv.swap 6 (7 + j)).trans e 13 = e 13 := by
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp only [h4, h5] at h3
    apply toNat_inj
    interval_cases j <;> simp [cnt, Finset.sum_range_succ] at h1 h3 ⊢ <;> omega
  have h2 : cnt 7 (fun i => b (e (7 + i)) (e 13)) = 6 * (b (e 6) (e 13)).toNat := by
    rw [cnt_succ, cnt_congr (q := fun _ => b (e 6) (e 13)) key, hb.irrefl]
    simp [cnt]
  omega

/-- The case in which seven vertices have at most six losses. -/
theorem no_lows (hb : Tour b) (bad : Bad (7 + 7) 32 b) (he : Lows 7 b e) : False := by
  -- the other seven vertices have at most six wins
  have h1 : ∀ i < 7, (cnt (7 + 7) fun x => b (e i) x) ≤ 6 := fun i hi => by
    by_contra h2
    have h3 := losses_add_wins hb ((he.rel.lt i).2 (by omega))
    refine no_eight hb bad (he.rel.comp (rel_swap (i := i) (j := 6) (by omega) (by omega)))
      fun j h4 h5 => ?_
    rw [Equiv.trans_apply]
    by_cases h6 : j = 6
    · rw [h6, Equiv.swap_apply_right]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) h6]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ j by omega)
      exact he.low j (by omega)
  -- they are the low vertices of the reversed tournament
  obtain ⟨u, hu, hu'⟩ := exists_rel (k := 7 + 7) (fun i => if i < 7 then 7 + i else i - 7)
    (fun i hi => by split_ifs <;> omega) (fun j hj i hij => by split_ifs <;> omega)
  have hu7 : ∀ i < 7, u (7 + i) = i := fun i hi => by
    rw [hu' _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have h2 : Lows 7 (fun i j => b j i) (u.trans e) :=
    ⟨he.rel.comp hu, fun i hi => by rw [Equiv.trans_apply, hu7 i hi]; exact h1 i hi⟩
  obtain ⟨P, hP, σ, hσ, h3⟩ := lows_regular hb bad he
  obtain ⟨Q, hQ, τ, hτ, h4⟩ := lows_regular hb.reverse bad.reverse h2
  have h5 : ∀ j < 7, ∀ i < j, arc (Q ^^^ (2 ^ 21 - 1)) i j = b (e (τ i)) (e (τ j)) :=
    fun j hj i hi => by
      have h6 := h4 i (by omega) j hj
      rw [Equiv.trans_apply, Equiv.trans_apply, hu7 _ ((hτ.lt i).2 (by omega)),
        hu7 _ ((hτ.lt j).2 hj), hb.anti _ _ fun h7 => by
          have := τ.injective (e.injective h7); omega] at h6
      have h7 := half_mono (i := j + 1) (j := 7) (by omega)
      have h8 := half_succ j
      rw [Nat.add_sub_cancel] at h7
      rw [arc, ite_eq_left hi, testBit_compl _ _ _ (by omega)]
      rw [arc, ite_eq_left hi] at h6
      rw [h6, Bool.not_not]
  have h6 : ∀ i < 7, ∀ j < 7, arc (Q ^^^ (2 ^ 21 - 1)) i j = b (e (τ i)) (e (τ j)) :=
    fun i hi j hj => by
      rcases lt_trichotomy i j with h7 | rfl | h7
      · exact h5 j hj i h7
      · rw [(tour_arc _).irrefl, hb.irrefl]
      · rw [(tour_arc _).anti _ _ (by omega), hb.anti _ _ fun h8 => by
          have := τ.injective (e.injective h8); omega, h5 i hi j h7]
  obtain ⟨⟨r, hr, h7⟩, -⟩ := he.pair hb le_rfl (by norm_num) bad hσ hτ h3 h6
  -- all four remaining pairs are refuted
  have h8 : ∀ lo hi, lo ≤ r → r < hi → ¬ refute 7 32 P (Q ^^^ (2 ^ 21 - 1)) lo hi = true :=
    fun lo hi h9 h10 h11 => by
      rw [h7 lo hi h9 h10] at h11
      exact absurd h11 (by simp)
  have h9 : ∀ c ∈ reps 7 7, c = 1862522 ∨ c = 936691 := by decide
  have e1 : 1862522 ^^^ (2 ^ 21 - 1) = 234629 := by decide +kernel
  have e2 : 936691 ^^^ (2 ^ 21 - 1) = 1160460 := by decide +kernel
  have hr : r < 128 := hr
  rcases h9 P hP with rfl | rfl <;> rcases h9 Q hQ with rfl | rfl
  · rw [e1] at h8
    rcases lt_or_ge r 82 with h10 | h10
    · exact h8 0 82 (Nat.zero_le r) h10 regular_1862522_234629_0
    · exact h8 82 128 h10 hr regular_1862522_234629_82
  · rw [e2] at h8
    rcases lt_or_ge r 73 with h10 | h10
    · exact h8 0 73 (Nat.zero_le r) h10 regular_1862522_1160460_0
    · exact h8 73 128 h10 hr regular_1862522_1160460_73
  · rw [e1] at h8
    rcases lt_or_ge r 35 with h10 | h10
    · exact h8 0 35 (Nat.zero_le r) h10 regular_936691_234629_0
    rcases lt_or_ge r 52 with h11 | h11
    · exact h8 35 52 h10 h11 regular_936691_234629_35
    rcases lt_or_ge r 82 with h12 | h12
    · exact h8 52 82 h11 h12 regular_936691_234629_52
    · exact h8 82 128 h12 hr regular_936691_234629_82
  · rw [e2] at h8
    rcases lt_or_ge r 22 with h10 | h10
    · exact h8 0 22 (Nat.zero_le r) h10 regular_936691_1160460_0
    rcases lt_or_ge r 38 with h11 | h11
    · exact h8 22 38 h10 h11 regular_936691_1160460_22
    rcases lt_or_ge r 50 with h12 | h12
    · exact h8 38 50 h11 h12 regular_936691_1160460_38
    rcases lt_or_ge r 73 with h13 | h13
    · exact h8 50 73 h12 h13 regular_936691_1160460_50
    rcases lt_or_ge r 88 with h14 | h14
    · exact h8 73 88 h13 h14 regular_936691_1160460_73
    · exact h8 88 128 h14 hr regular_936691_1160460_88

/-- Every tournament with 14 vertices has an order with at most 31 backward arcs. -/
theorem bound14 (hb : Tour b) : ∃ c < 32, Ord b (2 ^ (7 + 7) - 1) c := by
  by_contra h1
  have bad : Bad (7 + 7) 32 b := fun c hc => by
    by_contra h2
    exact h1 ⟨c, by omega, hc⟩
  rcases exists_lows hb 7 with ⟨e, he⟩ | ⟨e, he⟩
  · exact no_lows hb bad he
  · exact no_lows hb.reverse bad.reverse he

end Slater
