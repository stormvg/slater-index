module

public import Slater.Relabel

/-!
# From pairs of halves to all tournaments

A tournament on `2 q` vertices, or its reverse, has `q` vertices with at most `q - 1` losses.  They
form the half `P`; the other vertices form the half `Q`.  If every order had `t` backward arcs or
more, the checker would have to answer `false` for the two codes, and the indices of the two halves
would have to be large.
-/

@[expose] public section

namespace Slater

open Finset

variable {q t n m k c P Q S : ℕ} {b b' : ℕ → ℕ → Bool} {e σ τ : Equiv.Perm ℕ}

/-! ### Preparations -/

theorem Ord.congr (h : Ord b S c) (hS : S < 2 ^ m) (hb : ∀ i < m, ∀ j < m, b i j = b' i j) :
    Ord b' S c := by
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨l, hl, ?_⟩
  have h1 : ∀ i ∈ l, i < m := fun i hi => lt_of_testBit hS ((hl.2 i).1 hi)
  clear hl
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [cost, cost, ih fun i hi => h1 i (List.mem_cons_of_mem _ hi)]
    congr 1
    refine List.countP_congr fun y hy => ?_
    rw [hb y (h1 y (List.mem_cons_of_mem _ hy)) x (h1 x List.mem_cons_self)]

theorem cnt_false (n : ℕ) : cnt n (fun _ => false) = 0 := by simp [cnt]

theorem cnt_single {x : ℕ} (hx : x < n) : cnt n (fun i => decide (x = i)) = 1 := by
  rw [cnt, Finset.sum_eq_single x]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · intro h; exact absurd (mem_range.2 hx) h

theorem losses_add_wins (hb : Tour b) {x : ℕ} (hx : x < n) :
    (cnt n fun i => b i x) + (cnt n fun i => b x i) + 1 = n := by
  have h : (cnt n fun i => b i x) + (cnt n fun i => b x i) + cnt n (fun i => decide (x = i)) =
      cnt n fun _ => true := by
    simp only [cnt, ← sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x = i
    · subst h; simp [hb.irrefl]
    · rw [hb.anti i x (Ne.symm h), decide_eq_false h]; cases b x i <;> rfl
  rwa [cnt_single hx, cnt_true] at h

theorem cnt_not (n : ℕ) (p : ℕ → Bool) : cnt n p + (cnt n fun i => !p i) = n := by
  rw [cnt_add]
  conv_rhs => rw [← cnt_true n]
  exact Finset.sum_congr rfl fun i _ => by cases p i <;> rfl

/-- If `k` vertices have the property `p`, a relabelling brings them to the last `k` places. -/
theorem exists_last {p : ℕ → Bool} (h : k ≤ cnt n p) :
    ∃ e, Rel n e ∧ ∀ i, n - k ≤ i → i < n → p (e i) = true := by
  induction k with
  | zero => exact ⟨Equiv.refl ℕ, rel_refl n, fun i h1 h2 => by omega⟩
  | succ k ih =>
    obtain ⟨e, he, h1⟩ := ih (by omega)
    have hkn : k + 1 ≤ n := h.trans (cnt_le n p)
    have h2 : ∃ i < n - k, p (e i) = true := by
      by_contra h3
      have h4 : ∀ i < n - k, p (e i) = false := fun i hi => by
        by_contra h5
        exact h3 ⟨i, hi, by simpa using h5⟩
      have h5 := cnt_add_range (n - k) k fun i => p (e i)
      rw [show n - k + k = n by omega, cnt_rel he, cnt_congr h4, cnt_false] at h5
      have h6 := cnt_le k fun i => p (e (n - k + i))
      omega
    obtain ⟨i, hi, hp⟩ := h2
    refine ⟨(Equiv.swap i (n - k - 1)).trans e, he.comp (rel_swap (by omega) (by omega)),
      fun j h3 h4 => ?_⟩
    rw [Equiv.trans_apply]
    by_cases h5 : j = n - k - 1
    · rw [h5, Equiv.swap_apply_right]; exact hp
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) h5]; exact h1 j (by omega) h4

/-! ### The pair of halves -/

/-- `b` needs at least `t` backward arcs on its first `n` vertices. -/
def Bad (n t : ℕ) (b : ℕ → ℕ → Bool) : Prop := ∀ c, Ord b (2 ^ n - 1) c → t ≤ c

theorem Bad.reverse (h : Bad n t b) : Bad n t fun i j => b j i := fun c hc => h c hc.reverse

/-- The relabelling `e` puts vertices with few losses into the last `q` places. -/
structure Lows (q : ℕ) (b : ℕ → ℕ → Bool) (e : Equiv.Perm ℕ) : Prop where
  rel : Rel (q + q) e
  low : ∀ i < q, (cnt (q + q) fun x => b x (e (q + i))) ≤ q - 1

theorem pow_sub_one_lt (n : ℕ) : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (by positivity) (by norm_num)

/-- If `P` and `Q` are codes of the two halves, the checker cannot refute this pair, and the two
halves have large indices. -/
theorem Lows.pair (hb : Tour b) (hq : q ≤ 7) (hq0 : 0 < q) (bad : Bad (q + q) t b) (he : Lows q b e)
    (hσ : Rel q σ) (hτ : Rel q τ)
    (hP : ∀ i < q, ∀ j < q, arc P i j = b (e (q + σ i)) (e (q + σ j)))
    (hQ : ∀ i < q, ∀ j < q, arc Q i j = b (e (τ i)) (e (τ j))) :
    (∃ r < 2 ^ q, ∀ lo hi, lo ≤ r → r < hi → refute q t P Q lo hi = false) ∧
      ∀ x y, Ord (arc P) (2 ^ q - 1) x → Ord (arc Q) (2 ^ q - 1) y →
        t ≤ x + y + q * (q - 1) / 2 := by
  obtain ⟨u, hu, hu'⟩ := exists_rel (k := q + q) (fun i => if i < q then τ i else q + σ (i - q))
    (fun i hi => by
      split_ifs with h
      · have := (hτ.lt i).2 h; omega
      · have := (hσ.lt (i - q)).2 (by omega); omega)
    (fun j hj i hij => by
      split_ifs with h1 h2 h2
      · intro h; have := τ.injective h; omega
      · have := (hτ.lt i).2 h1; omega
      · omega
      · intro h; have := σ.injective (Nat.add_left_cancel h); omega)
  have u1 : ∀ i < q, u i = τ i := fun i hi => by rw [hu' i (by omega), ite_eq_left hi]
  have u2 : ∀ i < q, u (q + i) = q + σ i := fun i hi => by
    rw [hu' _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  set b₂ : ℕ → ℕ → Bool := fun i j => b (e (u i)) (e (u j)) with hb₂
  have hbt : Tour b₂ := (hb.rel e).rel u
  have low₂ : ∀ j < q, (cnt (q + q) fun i => b₂ i (q + j)) ≤ q - 1 := fun j hj => by
    simp only [hb₂, u2 j hj]
    rw [cnt_rel hu fun i => b (e i) (e (q + σ j)), cnt_rel he.rel fun i => b i (e (q + σ j))]
    exact he.low _ ((hσ.lt j).2 hj)
  have bad₂ : Bad (q + q) t b₂ := fun c hc =>
    bad c (Ord.rel he.rel (Ord.rel (b := fun i j => b (e i) (e j)) hu hc))
  have hP₂ : ∀ i < q, ∀ j < q, arc P i j = b₂ (q + i) (q + j) := fun i hi j hj => by
    simp only [hb₂, u2 i hi, u2 j hj, hP i hi j hj]
  have hQ₂ : ∀ i < q, ∀ j < q, arc Q i j = b₂ i j := fun i hi j hj => by
    simp only [hb₂, u1 i hi, u1 j hj, hQ i hi j hj]
  refine ⟨Low.refute (b := b₂) ⟨hbt, hq, fun j hj i hij => ?_, low₂, bad₂⟩ hq0 fun j hj i hij => ?_,
    fun x y hx hy => ?_⟩
  · rw [testBit_row hij, hP₂ i (by omega) j hj]
  · rw [testBit_row hij, hQ₂ i (by omega) j hj]
  · have h1 : Ord (fun i j => b₂ (q + i) (q + j)) (2 ^ q - 1) x := hx.congr (pow_sub_one_lt q) hP₂
    have h2 : Ord b₂ (2 ^ q - 1) y := hy.congr (pow_sub_one_lt q) hQ₂
    have h3 : ∀ i, ((2 ^ q - 1) <<< q).testBit i = (decide (q ≤ i) && decide (i - q < q)) :=
      fun i => by rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    have h4 : cnt (q + q) ((2 ^ q - 1) <<< q).testBit = q := by
      rw [cnt_add_range, cnt_congr (q := fun _ => false) fun i hi => by
        rw [h3, decide_eq_false (by omega), Bool.false_and], cnt_false, zero_add,
        cnt_congr (q := fun _ => true) fun i hi => by
          rw [h3, decide_eq_true (by omega), decide_eq_true (by omega), Bool.and_self], cnt_true]
    obtain ⟨c, hc, h5⟩ := Ord.lowFirst (N := q + q) (h := q - 1) hbt h1.shift h2
      (fun i => by
        rw [h3, Nat.testBit_two_pow_sub_one]
        by_cases h6 : q ≤ i <;> by_cases h7 : i - q < q <;>
          simp [h6, h7] <;> omega)
      (fun i h6 => by
        rw [h3, Bool.and_eq_true, decide_eq_true_eq] at h6
        rw [Nat.testBit_two_pow_sub_one, decide_eq_false (by omega)])
      (fun i hi h6 => by
        rw [h3, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h6
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h6.1
        exact low₂ i (by omega))
    have h6 := bad₂ c hc
    rw [h4, mul_comm (q - 1) q] at h5
    have h7 : q * (q - 1) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_pred_self q)
    omega

/-- Complete lists of the tournaments with `q` vertices, sorted by index. -/
structure Lists (q A : ℕ) (cls : ℕ → List ℕ) : Prop where
  complete : Complete q (upTo cls A)
  index : ∀ a ≤ A, ∀ c ∈ cls a, ∃ x ≤ a, Ord (arc c) (2 ^ q - 1) x

variable {A : ℕ} {cls : ℕ → List ℕ}

/-- The two halves have codes in the lists that the checker cannot refute. -/
theorem Lows.codes (hb : Tour b) (hq : q ≤ 7) (hq0 : 0 < q) (bad : Bad (q + q) t b)
    (he : Lows q b e) (H : Lists q A cls) :
    ∃ a ≤ A, ∃ P ∈ cls a, ∃ a' ≤ A, ∃ Q ∈ cls a', ∃ σ, Rel q σ ∧
      (∀ i < q, ∀ j < q, arc P i j = b (e (q + σ i)) (e (q + σ j))) ∧
      t ≤ a + a' + q * (q - 1) / 2 ∧ refute q t P Q 0 (2 ^ q) = false := by
  obtain ⟨P, hP, σ, hσ, h1⟩ := H.complete (fun i j => b (e (q + i)) (e (q + j)))
    ((hb.rel e).comap (e := fun i => q + i) fun _ _ h => by simpa using h)
  obtain ⟨Q, hQ, τ, hτ, h2⟩ := H.complete (fun i j => b (e i) (e j)) (hb.rel e)
  obtain ⟨a, ha, hP⟩ := mem_upTo.1 hP
  obtain ⟨a', ha', hQ⟩ := mem_upTo.1 hQ
  obtain ⟨⟨r, hr, h3⟩, h4⟩ := he.pair hb hq hq0 bad hσ hτ h1 h2
  obtain ⟨x, hx, hx'⟩ := H.index a ha P hP
  obtain ⟨y, hy, hy'⟩ := H.index a' ha' Q hQ
  have h5 := h4 x y hx' hy'
  exact ⟨a, ha, P, hP, a', ha', Q, hQ, σ, hσ, h1, by omega, h3 0 _ (Nat.zero_le r) hr⟩

/-- A tournament or its reverse has enough vertices with few losses. -/
theorem exists_lows (hb : Tour b) (q : ℕ) :
    (∃ e, Lows q b e) ∨ ∃ e, Lows q (fun i j => b j i) e := by
  have h1 := cnt_not (q + q) fun x => decide ((cnt (q + q) fun i => b i x) ≤ q - 1)
  rcases le_or_gt q (cnt (q + q) fun x => decide ((cnt (q + q) fun i => b i x) ≤ q - 1)) with h | h
  · obtain ⟨e, he, h2⟩ := exists_last h
    exact Or.inl ⟨e, he, fun i hi => of_decide_eq_true (h2 (q + i) (by omega) (by omega))⟩
  · obtain ⟨e, he, h2⟩ := exists_last (n := q + q) (k := q)
      (p := fun x => !decide ((cnt (q + q) fun i => b i x) ≤ q - 1)) (by omega)
    refine Or.inr ⟨e, he, fun i hi => ?_⟩
    have h3 := h2 (q + i) (by omega) (by omega)
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h3
    have h4 := losses_add_wins hb ((he.lt (q + i)).2 (by omega))
    omega

/-- The bound for `2 q` vertices from a computation that refutes all pairs of halves. -/
theorem Lists.bound (H : Lists q A cls) (hq : q ≤ 7) (hq0 : 0 < q)
    (h : ∀ a ≤ A, ∀ a' ≤ A, t ≤ a + a' + q * (q - 1) / 2 → pairsOK q t (cls a) (cls a') = true)
    (hb : Tour b) : ∃ c < t, Ord b (2 ^ (q + q) - 1) c := by
  by_contra h1
  have bad : Bad (q + q) t b := fun c hc => by
    by_contra h2
    exact h1 ⟨c, by omega, hc⟩
  have key : ∀ b, Tour b → Bad (q + q) t b → ∀ e, ¬ Lows q b e := fun b hb bad e he => by
    obtain ⟨a, ha, P, hP, a', ha', Q, hQ, -, -, -, h2, h3⟩ := he.codes hb hq hq0 bad H
    rw [pairsOK_sound (h a ha a' ha' h2) P hP Q hQ] at h3
    exact absurd h3 (by simp)
  rcases exists_lows hb q with ⟨e, he⟩ | ⟨e, he⟩
  · exact key b hb bad e he
  · exact key _ hb.reverse bad.reverse e he

/-- Adding a vertex to a tournament with `q + q` vertices. -/
theorem bound_succ {u : ℕ} (h : ∀ b, Tour b → ∃ c ≤ u, Ord b (2 ^ (q + q) - 1) c) (hb : Tour b) :
    ∃ c ≤ u + q, Ord b (2 ^ (q + q + 1) - 1) c := by
  have key : ∀ b, Tour b → (cnt (q + q) fun i => b i (q + q)) ≤ q →
      ∃ c ≤ u + q, Ord b (2 ^ (q + q + 1) - 1) c := fun b hb h1 => by
    obtain ⟨c, hc, h2⟩ := h b hb
    have h3 := h2.cons (y := q + q) (pow_sub_one_lt _) (Nat.testBit_lt_two_pow (pow_sub_one_lt _))
    rw [Nat.xor_comm, two_pow_sub_one_xor] at h3
    refine ⟨_, ?_, h3⟩
    have h4 : (cnt (q + q) fun i => (2 ^ (q + q) - 1).testBit i && b i (q + q)) =
        cnt (q + q) fun i => b i (q + q) := cnt_congr fun i hi => by
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]
    omega
  rcases le_or_gt (cnt (q + q) fun i => b i (q + q)) q with h1 | h1
  · exact key b hb h1
  · have h2 := losses_add_wins (n := q + q + 1) hb (Nat.lt_succ_self (q + q))
    rw [cnt_succ, cnt_succ, hb.irrefl] at h2
    obtain ⟨c, hc, h3⟩ := key _ hb.reverse (by rw [Bool.toNat_false] at h2; omega)
    exact ⟨c, hc, h3.reverse⟩

end Slater
