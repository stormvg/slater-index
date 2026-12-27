module

public import Slater.Defs
public import Slater.Fourteen
public import Slater.Examples
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# The largest Slater index for all `n ≤ 15`

The orders of the previous files are translated into transitive tournaments, and all bounds are put
together.  Main results:

* `Slater.table`: the largest Slater index of a tournament with `n` vertices for all `n ≤ 15`
* `Slater.fourteen`, `Slater.fifteen`: the cases `n = 14` and `n = 15`
-/

@[expose] public section

namespace Slater

open Finset

variable {n : ℕ} {b b' : ℕ → ℕ → Bool}

/-! ### Orders and transitive tournaments -/

/-- In an order that comes from the tournament `b'`, the backward arcs are those that `b'`
reverses. -/
theorem cost_of_pairwise (hb' : Tour b') (hb : Tour b) (l : List ℕ)
    (h : l.Pairwise fun x y => b' x y = true) :
    cost b l = (l.map fun x => l.countP fun y => b y x && b' x y).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rw [cost, ih h.2, List.map_cons, List.sum_cons, List.countP_cons, hb.irrefl]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
    congr 1
    · exact List.countP_congr fun y hy => by rw [h.1 y hy, Bool.and_true]
    · refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
      have h1 : b' z x = false := by
        by_cases h2 : z = x
        · rw [h2, hb'.irrefl]
        · rw [hb'.anti z x h2, h.1 z hz]; rfl
      rw [List.countP_cons, h1]; simp

theorem cost_eq_sum (hb' : Tour b') (hb : Tour b) {l : List ℕ} (hl : Enum l (2 ^ n - 1))
    (h : l.Pairwise fun x y => b' x y = true) :
    cost b l = ∑ x ∈ range n, ∑ y ∈ range n, (b y x && b' x y).toNat := by
  have h1 : 2 ^ n - 1 < 2 ^ n := pow_sub_one_lt n
  have h2 : ∀ i < n, (2 ^ n - 1).testBit i = true := fun i hi => by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  rw [cost_of_pairwise hb' hb l h, sum_enum hl h1]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h2 x (mem_range.1 hx), ite_eq_left rfl, countP_enum hl h1]
  exact Finset.sum_congr rfl fun y hy => by beta_reduce; rw [h2 y (mem_range.1 hy), Bool.true_and]

open Classical in
/-- A tournament on `Fin n` as a tournament on all natural numbers. -/
noncomputable def toNatB (T : Tournament (Fin n)) (i j : ℕ) : Bool :=
  if h : i < n ∧ j < n then decide (T.Beats ⟨i, h.1⟩ ⟨j, h.2⟩) else decide (i < j)

theorem toNatB_val (T : Tournament (Fin n)) (x y : Fin n) : toNatB T x y = true ↔ T.Beats x y := by
  classical
  rw [toNatB, dite_eq_left ⟨x.2, y.2⟩, decide_eq_true_eq]

theorem tour_toNatB (T : Tournament (Fin n)) : Tour (toNatB T) := by
  classical
  constructor
  · intro i
    rw [toNatB]
    split_ifs with h
    · exact decide_eq_false (T.irrefl _)
    · exact decide_eq_false (lt_irrefl i)
  · intro i j hij
    by_cases h : i < n ∧ j < n
    · rw [toNatB, toNatB, dite_eq_left h, dite_eq_left h.symm, ← decide_not, decide_eq_decide]
      exact T.total _ _ fun h1 => hij (congrArg Fin.val h1)
    · rw [toNatB, toNatB, dite_eq_right h, dite_eq_right fun h1 => h h1.symm, ← decide_not,
        decide_eq_decide]
      omega

theorem ncard_reversedArcs (T T' : Tournament (Fin n)) : (T.reversedArcs T').ncard =
    ∑ x ∈ range n, ∑ y ∈ range n, (toNatB T y x && toNatB T' x y).toNat := by
  classical
  have h : T.reversedArcs T' = ((univ : Finset (Fin n × Fin n)).filter fun a =>
      T.Beats a.1 a.2 ∧ T'.Beats a.2 a.1 : Finset (Fin n × Fin n)) := by
    ext a; simp [Tournament.reversedArcs]
  rw [h, Set.ncard_coe_finset, Finset.card_filter, Fintype.sum_prod_type_right, Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 := toNatB_val T y x
  have h2 := toNatB_val T' x y
  split_ifs with h3
  · rw [h1.2 h3.1, h2.2 h3.2]; rfl
  · cases h4 : toNatB T y x <;> cases h5 : toNatB T' x y <;> simp_all

/-- Every transitive tournament comes from an order. -/
theorem exists_order (T' : Tournament (Fin n)) (h : T'.IsTransitive) :
    ∃ l, Enum l (2 ^ n - 1) ∧ l.Pairwise fun x y => toNatB T' x y = true := by
  classical
  let le : Fin n → Fin n → Bool := fun x y => decide (x = y ∨ T'.Beats x y)
  have h1 : ((List.finRange n).mergeSort le).Pairwise fun x y => le x y = true := by
    apply List.pairwise_mergeSort
    · intro x y z hxy hyz
      simp only [le, decide_eq_true_eq] at hxy hyz ⊢
      rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact Or.inr (h x y z hxy hyz)
    · intro x y
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      by_cases hxy : x = y
      · exact Or.inl (Or.inl hxy)
      · by_cases h2 : T'.Beats x y
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (Or.inr ((T'.total y x (Ne.symm hxy)).2 h2))
  have h2 : ((List.finRange n).mergeSort le).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_finRange n)
  refine ⟨((List.finRange n).mergeSort le).map Fin.val, ⟨h2.map Fin.val_injective, fun i => ?_⟩, ?_⟩
  · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨x, -, rfl⟩; exact x.2
    · intro hi; exact ⟨⟨i, hi⟩, (List.mergeSort_perm _ _).mem_iff.2 (List.mem_finRange _), rfl⟩
  · rw [List.pairwise_map]
    refine (h1.and h2).imp fun {x y} hxy => ?_
    rw [toNatB_val]
    simp only [le, decide_eq_true_eq] at hxy
    exact hxy.1.resolve_left hxy.2

/-- Every order gives a transitive tournament. -/
theorem slaterIndex_le (T : Tournament (Fin n)) {c : ℕ} (h : Ord (toNatB T) (2 ^ n - 1) c) :
    T.slaterIndex ≤ c := by
  obtain ⟨l, hl, rfl⟩ := h
  have h1 : ∀ x : Fin n, x.val ∈ l := fun x => by
    rw [hl.2, Nat.testBit_two_pow_sub_one, decide_eq_true x.2]
  let T' : Tournament (Fin n) :=
    { Beats := fun x y => l.idxOf x.val < l.idxOf y.val
      irrefl := fun x => lt_irrefl _
      total := fun x y hxy => by
        have h2 : l.idxOf x.val ≠ l.idxOf y.val := fun h3 =>
          hxy (Fin.val_injective ((List.idxOf_inj (h1 x)).1 h3))
        omega }
  refine Nat.sInf_le ⟨T', fun x y z hxy hyz => lt_trans hxy hyz, ?_⟩
  rw [ncard_reversedArcs, ← cost_eq_sum (tour_toNatB T') (tour_toNatB T) hl]
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h3 : ∀ k (hk : k < l.length), l[k] < n := fun k hk => by
    have h4 := (hl.2 _).1 (List.getElem_mem hk)
    rwa [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h4
  have h4 := (toNatB_val T' ⟨l[i], h3 i hi⟩ ⟨l[j], h3 j hj⟩).2
    (show l.idxOf l[i] < l.idxOf l[j] by
      rw [hl.1.idxOf_getElem, hl.1.idxOf_getElem]; exact hij)
  exact h4

theorem le_slaterIndex (T : Tournament (Fin n)) {v : ℕ}
    (h : ∀ l, Enum l (2 ^ n - 1) → v ≤ cost (toNatB T) l) : v ≤ T.slaterIndex := by
  refine le_csInf ⟨_, ⟨fun x y => x < y, fun x => lt_irrefl x, fun x y hxy => ?_⟩,
    fun x y z hxy hyz => lt_trans hxy hyz, rfl⟩ ?_
  · rw [not_lt]; exact ⟨le_of_lt, fun h1 => lt_of_le_of_ne h1 hxy⟩
  · rintro k ⟨T', hT', rfl⟩
    obtain ⟨l, hl, hl'⟩ := exists_order T' hT'
    rw [ncard_reversedArcs, ← cost_eq_sum (tour_toNatB T') (tour_toNatB T) hl hl']
    exact h l hl

/-! ### The largest index -/

/-- `v` is the largest Slater index of a tournament with `n` vertices. -/
theorem isGreatest_of {v c : ℕ} (hu : ∀ b, Tour b → ∃ c ≤ v, Ord b (2 ^ n - 1) c)
    (hl : ∀ l, Enum l (2 ^ n - 1) → v ≤ cost (arc c) l) :
    IsGreatest {k | ∃ T : Tournament (Fin n), T.slaterIndex = k} v := by
  have h1 : ∀ T : Tournament (Fin n), T.slaterIndex ≤ v := fun T => by
    obtain ⟨c, hc, h2⟩ := hu _ (tour_toNatB T)
    exact (slaterIndex_le T h2).trans hc
  refine ⟨?_, fun k ⟨T, hT⟩ => hT ▸ h1 T⟩
  let T : Tournament (Fin n) :=
    { Beats := fun x y => arc c x y = true
      irrefl := fun x => by rw [(tour_arc c).irrefl]; simp
      total := fun x y hxy => by
        rw [(tour_arc c).anti x y fun h2 => hxy (Fin.val_injective h2)]; simp }
  refine ⟨T, le_antisymm (h1 T) (le_slaterIndex T fun l hl' => ?_)⟩
  have h2 : ∀ i < n, ∀ j < n, toNatB T i j = arc c i j := fun i hi j hj => by
    have h3 := toNatB_val T ⟨i, hi⟩ ⟨j, hj⟩
    cases h4 : arc c i j
    · rw [← Bool.not_eq_true]
      exact fun h5 => by have := h3.1 h5; simp only [T, h4] at this; exact absurd this (by simp)
    · exact h3.2 h4
  have h3 : Ord (toNatB T) (2 ^ n - 1) (cost (toNatB T) l) := ⟨l, hl', rfl⟩
  obtain ⟨l', h4, h5⟩ := h3.congr (pow_sub_one_lt n) h2
  exact h5 ▸ hl l' h4

theorem upper0 (_ : Tour b) : ∃ c ≤ 0, Ord b (2 ^ (0 + 0) - 1) c := ⟨0, le_rfl, Ord.zero b⟩

theorem upper2 (hb : Tour b) : ∃ c ≤ 0, Ord b (2 ^ (1 + 1) - 1) c := by
  obtain ⟨c, hc, h⟩ := lists1.bound (t := 1) (by norm_num) (by norm_num)
    (fun a ha a' ha' h => by omega) hb
  exact ⟨c, by omega, h⟩

theorem upper4 (hb : Tour b) : ∃ c ≤ 1, Ord b (2 ^ (2 + 2) - 1) c := by
  obtain ⟨c, hc, h⟩ := lists2.bound (t := 2) (by norm_num) (by norm_num)
    (fun a ha a' ha' h => by omega) hb
  exact ⟨c, by omega, h⟩

theorem upper6 (hb : Tour b) : ∃ c ≤ 4, Ord b (2 ^ (3 + 3) - 1) c := by
  obtain ⟨c, hc, h⟩ := lists3.bound (t := 5) (by norm_num) (by norm_num)
    (fun a ha a' ha' h => by
      obtain rfl : a = 1 := by omega
      obtain rfl : a' = 1 := by omega
      exact pairs3_11) hb
  exact ⟨c, by omega, h⟩

theorem upper8 (hb : Tour b) : ∃ c ≤ 8, Ord b (2 ^ (4 + 4) - 1) c := by
  obtain ⟨c, hc, h⟩ := lists4.bound (t := 9) (by norm_num) (by norm_num)
    (fun a ha a' ha' h => by omega) hb
  exact ⟨c, by omega, h⟩

theorem upper10 (hb : Tour b) : ∃ c ≤ 15, Ord b (2 ^ (5 + 5) - 1) c := by
  obtain ⟨c, hc, h⟩ := lists5.bound (t := 16) (by norm_num) (by norm_num)
    (fun a ha a' ha' h => by
      obtain rfl : a = 3 := by omega
      obtain rfl : a' = 3 := by omega
      exact pairs5_33) hb
  exact ⟨c, by omega, h⟩

theorem upper12 (hb : Tour b) : ∃ c ≤ 22, Ord b (2 ^ (6 + 6) - 1) c := by
  obtain ⟨c, hc, h⟩ := lists6.bound (t := 23) (by norm_num) (by norm_num)
    (fun a ha a' ha' h => by
      obtain rfl : a = 4 := by omega
      obtain rfl : a' = 4 := by omega
      exact pairs6_44) hb
  exact ⟨c, by omega, h⟩

theorem upper14 (hb : Tour b) : ∃ c ≤ 31, Ord b (2 ^ (7 + 7) - 1) c := by
  obtain ⟨c, hc, h⟩ := bound14 hb
  exact ⟨c, by omega, h⟩

/-- **The largest Slater index of a tournament with 14 vertices is 31.** -/
theorem fourteen :
    IsGreatest {k | ∃ T : Tournament (Fin 14), T.slaterIndex = k} 31 :=
  isGreatest_of (fun _ hb => upper14 hb) fun _ => lowerOK_sound (by norm_num) lower14

/-- **The largest Slater index of a tournament with 15 vertices is 38.** -/
theorem fifteen :
    IsGreatest {k | ∃ T : Tournament (Fin 15), T.slaterIndex = k} 38 :=
  isGreatest_of (fun _ hb => bound_succ (q := 7) (fun _ hb => upper14 hb) hb) fun _ =>
    lowerOK_sound (by norm_num) lower15

/-- **The largest Slater index of a tournament with `n` vertices, for all `n ≤ 15`** (OEIS
A003141). -/
theorem table (n : Fin 16) :
    IsGreatest {k | ∃ T : Tournament (Fin n), T.slaterIndex = k}
      (![0, 0, 0, 1, 1, 3, 4, 7, 8, 12, 15, 20, 22, 28, 31, 38] n) := by
  fin_cases n
  · exact isGreatest_of (n := 0) (c := 0) (fun _ hb => upper0 hb) fun _ _ => Nat.zero_le _
  · exact isGreatest_of (n := 1) (c := 0)
      (fun _ hb => bound_succ (q := 0) (fun _ hb => upper0 hb) hb) fun _ _ => Nat.zero_le _
  · exact isGreatest_of (fun _ hb => upper2 hb) fun _ => lowerOK_sound (by norm_num) lower2
  · exact isGreatest_of (fun _ hb => bound_succ (q := 1) (fun _ hb => upper2 hb) hb) fun _ =>
      lowerOK_sound (by norm_num) lower3
  · exact isGreatest_of (fun _ hb => upper4 hb) fun _ => lowerOK_sound (by norm_num) lower4
  · exact isGreatest_of (fun _ hb => bound_succ (q := 2) (fun _ hb => upper4 hb) hb) fun _ =>
      lowerOK_sound (by norm_num) lower5
  · exact isGreatest_of (fun _ hb => upper6 hb) fun _ => lowerOK_sound (by norm_num) lower6
  · exact isGreatest_of (fun _ hb => bound_succ (q := 3) (fun _ hb => upper6 hb) hb) fun _ =>
      lowerOK_sound (by norm_num) lower7
  · exact isGreatest_of (fun _ hb => upper8 hb) fun _ => lowerOK_sound (by norm_num) lower8
  · exact isGreatest_of (fun _ hb => bound_succ (q := 4) (fun _ hb => upper8 hb) hb) fun _ =>
      lowerOK_sound (by norm_num) lower9
  · exact isGreatest_of (fun _ hb => upper10 hb) fun _ => lowerOK_sound (by norm_num) lower10
  · exact isGreatest_of (fun _ hb => bound_succ (q := 5) (fun _ hb => upper10 hb) hb) fun _ =>
      lowerOK_sound (by norm_num) lower11
  · exact isGreatest_of (fun _ hb => upper12 hb) fun _ => lowerOK_sound (by norm_num) lower12
  · exact isGreatest_of (fun _ hb => bound_succ (q := 6) (fun _ hb => upper12 hb) hb) fun _ =>
      lowerOK_sound (by norm_num) lower13
  · exact fourteen
  · exact fifteen

end Slater
