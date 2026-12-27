module

public import Slater.Search
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Finset.Card

/-!
# Relabelling, and complete lists of small tournaments

`Complete k l` says that every tournament with `k` vertices has one of the codes in the list `l`
after a relabelling of its vertices.  `Complete.step` derives such a list for `k + 1` vertices from
one for `k` vertices, using a table of permutations that is checked by the kernel.
-/

@[expose] public section

namespace Slater

open Finset

variable {k m n i j c : ℕ} {e e' : Equiv.Perm ℕ} {b : ℕ → ℕ → Bool}

/-! ### Relabellings -/

/-- `e` moves only the vertices `0, …, k - 1`. -/
def Rel (k : ℕ) (e : Equiv.Perm ℕ) : Prop := ∀ i, k ≤ i → e i = i

theorem Rel.lt (h : Rel k e) (i : ℕ) : e i < k ↔ i < k := by
  constructor
  · intro h1
    by_contra h2
    rw [h i (by omega)] at h1
    exact h2 h1
  · intro h1
    by_contra h2
    have := e.injective (h (e i) (by omega))
    omega

theorem Rel.comp (h : Rel k e) (h' : Rel k e') : Rel k (e'.trans e) := fun i hi => by
  rw [Equiv.trans_apply, h' i hi, h i hi]

theorem Rel.mono (h : Rel k e) (hkm : k ≤ m) : Rel m e := fun i hi => h i (hkm.trans hi)

theorem rel_refl (k : ℕ) : Rel k (Equiv.refl ℕ) := fun _ _ => rfl

theorem rel_swap (hi : i < k) (hj : j < k) : Rel k (Equiv.swap i j) := fun x hx =>
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

theorem exists_rel (f : ℕ → ℕ) (h1 : ∀ i < k, f i < k) (h2 : ∀ j < k, ∀ i < j, f i ≠ f j) :
    ∃ e, Rel k e ∧ ∀ i < k, e i = f i := by
  have h3 : ∀ i < k, ∀ j < k, f i = f j → i = j := fun i hi j hj h => by
    rcases lt_trichotomy i j with h4 | h4 | h4
    · exact absurd h (h2 j hj i h4)
    · exact h4
    · exact absurd h.symm (h2 i hi j h4)
  have h4 : (range k).image f = range k := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact mem_range.2 (h1 i (mem_range.1 hi))
    · rw [Finset.card_image_of_injOn]
      intro i hi j hj h
      exact h3 i (mem_range.1 hi) j (mem_range.1 hj) h
  let g : ℕ → ℕ := fun i => if i < k then f i else i
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      by_cases hi : i < k <;> by_cases hj : j < k <;> simp only [g, hi, hj, ↓reduceIte] at h
      · exact h3 i hi j hj h
      · have := h1 i hi; omega
      · have := h1 j hj; omega
      · exact h
    · intro x
      by_cases hx : x < k
      · rw [← mem_range, ← h4] at hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨i, by simp only [g, mem_range.1 hi, ↓reduceIte]⟩
      · exact ⟨x, by simp only [g, hx, ↓reduceIte]⟩
  refine ⟨Equiv.ofBijective g hg, fun i hi => ?_, fun i hi => ?_⟩
  · show g i = i
    simp only [g, show ¬ i < k by omega, ↓reduceIte]
  · show g i = f i
    simp only [g, hi, ↓reduceIte]

theorem cnt_rel (h : Rel k e) (p : ℕ → Bool) : cnt k (fun i => p (e i)) = cnt k p :=
  Finset.sum_equiv e (fun i => by rw [mem_range, mem_range, h.lt]) fun _ _ => rfl

theorem Ord.rel (h : Rel k e) (ho : Ord (fun i j => b (e i) (e j)) (2 ^ k - 1) c) :
    Ord b (2 ^ k - 1) c := by
  obtain ⟨l, hl, rfl⟩ := ho
  refine ⟨l.map e, ⟨hl.1.map e.injective, fun i => ?_⟩, cost_map _ _ _⟩
  rw [List.mem_map, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hl.2, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj
    exact (h.lt j).2 hj
  · intro hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    rw [hl.2, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, ← h.lt, e.apply_symm_apply]
    exact hi

theorem Tour.rel (hb : Tour b) (e : Equiv.Perm ℕ) : Tour fun i j => b (e i) (e j) :=
  hb.comap e.injective

/-! ### Codes -/

/-- The tournament with the code `c`: does `i` beat `j`? -/
def arc (c i j : ℕ) : Bool :=
  if i < j then c.testBit (j * (j - 1) / 2 + i)
  else if j < i then !c.testBit (i * (i - 1) / 2 + j) else false

theorem tour_arc (c : ℕ) : Tour (arc c) := by
  refine ⟨fun i => by simp [arc], fun i j h => ?_⟩
  rcases lt_or_gt_of_ne h with h1 | h1 <;>
    simp [arc, h1, Nat.lt_asymm h1]

theorem testBit_row (h : i < j) : (row c j).testBit i = arc c i j := by
  have e : row c j = (c >>> (j * (j - 1) / 2)) % 2 ^ j := rfl
  rw [e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, arc, decide_eq_true h, ite_eq_left h,
    Bool.true_and]

/-! ### Checking lists of codes -/

local notation:35 x:36 " &&' " y:35 => (@Bool.rec (fun _ => Bool) false y x)

/-- number `1` if `i` beats `j` in the tournament with code `c`, else `0` (for `i ≠ j`) -/
noncomputable def arcN (c i j : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
    (nbit c (Nat.add (Nat.div (Nat.mul i (Nat.sub i (nat_lit 1))) (nat_lit 2)) j))
    (bit c (Nat.add (Nat.div (Nat.mul j (Nat.sub j (nat_lit 1))) (nat_lit 2)) i)) (Nat.blt i j)

/-- the permutation packed into `s`, three bits for each image -/
def sig (s i : ℕ) : ℕ := Nat.mod (Nat.shiftRight s (Nat.mul (nat_lit 3) i)) (nat_lit 8)

/-- `f` holds for all numbers below `n` -/
noncomputable def allLt (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i ih => f i &&' ih) n

/-- `sig s` carries the tournament with code `c'` to the one with code `c`. -/
noncomputable def iso (m c' c s : ℕ) : Bool :=
  allLt m fun j => (Nat.blt (sig s j) m) &&' allLt j fun i =>
    (Nat.beq (arcN c' i j) (arcN c (sig s i) (sig s j))) &&'
      (@Bool.rec (fun _ => Bool) true false (Nat.beq (sig s i) (sig s j)))

/-- a list of codes with at most 21 bits as one number -/
noncomputable def pack (l : List ℕ) : ℕ :=
  List.rec (nat_lit 0) (fun c _ ih => Nat.add c (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 21)) ih)) l
/-- entry number `t` of the packed list -/
def entry (X t : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight X (Nat.mul (nat_lit 21) t)) (Nat.pow (nat_lit 2) (nat_lit 21))

/-- Every extension of the tournament `c` with `k` vertices by one vertex is isomorphic to one in
the list that is packed into `X` and has length `len`.  The certificate `z` has 30 bits for each of
the `2 ^ k` extensions: 9 bits for the position in the list and 21 bits for the permutation. -/
noncomputable def stepOK (k X len c z : ℕ) : Bool :=
  (fun N => (Nat.blt c N) &&' allLt (Nat.pow (nat_lit 2) k) fun r =>
    (fun w => (fun t => (Nat.blt t len) &&' iso (Nat.succ k) (entry X t) (Nat.add c (Nat.mul r N))
        (Nat.div w (nat_lit 512))) (Nat.mod w (nat_lit 512)))
      (Nat.mod (Nat.shiftRight z (Nat.mul (nat_lit 30) r)) (Nat.pow (nat_lit 2) (nat_lit 30))))
    (Nat.pow (nat_lit 2) (Nat.div (Nat.mul k (Nat.sub k (nat_lit 1))) (nat_lit 2)))

/-- The lists `f n, …, f 1, f 0`, one after the other. -/
noncomputable def upTo (f : ℕ → List ℕ) (n : ℕ) : List ℕ :=
  Nat.rec (f (nat_lit 0)) (fun k ih => f (Nat.succ k) ++ ih) n

/-- `stepOK` for all codes in `l`, with the certificates in `zs` -/
noncomputable def stepsOK (k X len : ℕ) (l : List ℕ) : List ℕ → Bool :=
  List.rec (fun _ => true)
    (fun c _ ih zs => List.rec false (fun z zs _ => (stepOK k X len c z) &&' ih zs) zs) l

/-- all entries have at most 21 bits -/
noncomputable def smallOK (l : List ℕ) : Bool :=
  List.rec true (fun c _ ih => (Nat.blt c (Nat.pow (nat_lit 2) (nat_lit 21))) &&' ih) l

theorem and_eq (x y : Bool) : (x &&' y) = (x && y) := by cases x <;> rfl

theorem allLt_iff (n : ℕ) (f : ℕ → Bool) : allLt n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => exact ⟨fun _ i hi => absurd hi (by omega), fun _ => rfl⟩
  | succ n ih =>
    have e : allLt (n + 1) f = (f n && allLt n f) := and_eq _ _
    rw [e, Bool.and_eq_true, ih]
    exact ⟨fun h i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h.2 i) fun h1 => h1 ▸ h.1,
      fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩

theorem smallOK_iff (l : List ℕ) : smallOK l = true ↔ ∀ c ∈ l, c < 2 ^ 21 := by
  induction l with
  | nil => exact ⟨fun _ c hc => absurd hc List.not_mem_nil, fun _ => rfl⟩
  | cons c l ih =>
    have e : smallOK (c :: l) = (Nat.blt c (2 ^ 21) && smallOK l) := and_eq _ _
    rw [e, Bool.and_eq_true, Nat.blt_eq, ih, List.forall_mem_cons]

theorem entry_mem {l : List ℕ} (h : ∀ c ∈ l, c < 2 ^ 21) : ∀ {t : ℕ}, t < l.length →
    entry (pack l) t ∈ l := by
  induction l with
  | nil => intro t ht; exact absurd ht (by simp)
  | cons c l ih =>
    intro t ht
    have e : ∀ t, entry (pack (c :: l)) t = ((c + 2 ^ 21 * pack l) >>> (21 * t)) % 2 ^ 21 :=
      fun _ => rfl
    have hc := h c List.mem_cons_self
    rw [e]
    cases t with
    | zero =>
      rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      exact List.mem_cons_self
    | succ t =>
      have h1 : (c + 2 ^ 21 * pack l) >>> (21 * (t + 1)) = pack l >>> (21 * t) := by
        rw [show 21 * (t + 1) = 21 + 21 * t by ring, Nat.shiftRight_add]
        congr 1
        rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by norm_num),
          Nat.div_eq_of_lt hc, zero_add]
      rw [h1]
      exact List.mem_cons_of_mem _ (ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
        (by simpa using ht))

theorem mem_upTo {f : ℕ → List ℕ} : c ∈ upTo f n ↔ ∃ a ≤ n, c ∈ f a := by
  induction n with
  | zero => exact ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨a, ha, h⟩ => by
      obtain rfl : a = 0 := by omega
      exact h⟩
  | succ n ih =>
    have e : upTo f (n + 1) = f (n + 1) ++ upTo f n := rfl
    rw [e, List.mem_append, ih]
    constructor
    · rintro (h | ⟨a, ha, h⟩)
      · exact ⟨_, le_rfl, h⟩
      · exact ⟨a, by omega, h⟩
    · rintro ⟨a, ha, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le ha) with h1 | rfl
      · exact Or.inr ⟨a, by omega, h⟩
      · exact Or.inl h

theorem blt_iff {x y : ℕ} : Nat.blt x y = true ↔ x < y := by
  rw [Nat.blt_eq]

theorem arcN_eq (h : i ≠ j) : arcN c i j = (arc c i j).toNat := by
  have e : arcN c i j = @Bool.rec (fun _ => ℕ) (nbit c (i * (i - 1) / 2 + j))
    (bit c (j * (j - 1) / 2 + i)) (Nat.blt i j) := rfl
  rw [e, arc]
  by_cases h1 : i < j
  · rw [blt_iff.2 h1, ite_eq_left h1, bit_eq]
  · have h2 : Nat.blt i j = false := by rw [← Bool.not_eq_true, blt_iff]; exact h1
    rw [h2, ite_eq_right h1, ite_eq_left (by omega : j < i), nbit_eq]

theorem toNat_inj {x y : Bool} (h : x.toNat = y.toNat) : x = y := by
  cases x <;> cases y <;> simp_all

theorem iso_sound {c' s : ℕ} (h : iso m c' c s = true) :
    ∃ e, Rel m e ∧ ∀ i < m, ∀ j < m, arc c' i j = arc c (e i) (e j) := by
  rw [iso, allLt_iff] at h
  have h1 : ∀ j < m, sig s j < m ∧ ∀ i < j, sig s i ≠ sig s j ∧
      arcN c' i j = arcN c (sig s i) (sig s j) := fun j hj => by
    have h2 := h j hj
    rw [and_eq, Bool.and_eq_true, blt_iff, allLt_iff] at h2
    refine ⟨h2.1, fun i hi => ?_⟩
    have h3 := h2.2 i hi
    rw [and_eq, Bool.and_eq_true, Nat.beq_eq] at h3
    refine ⟨fun h4 => ?_, h3.1⟩
    rw [h4, Nat.beq_refl] at h3
    exact absurd h3.2 (by simp)
  obtain ⟨e, he, he'⟩ := exists_rel (sig s) (fun i hi => (h1 i hi).1) fun j hj i hi =>
    ((h1 j hj).2 i hi).1
  have h2 : ∀ j < m, ∀ i < j, arc c' i j = arc c (e i) (e j) := fun j hj i hi => by
    have h3 := (h1 j hj).2 i hi
    rw [arcN_eq (by omega), arcN_eq h3.1] at h3
    rw [he' i (by omega), he' j hj]
    exact toNat_inj h3.2
  refine ⟨e, he, fun i hi j hj => ?_⟩
  rcases lt_trichotomy i j with h3 | rfl | h3
  · exact h2 j hj i h3
  · rw [(tour_arc c').irrefl, (tour_arc c).irrefl]
  · rw [(tour_arc c').anti _ _ (by omega), (tour_arc c).anti _ _ fun h4 => by
      have := e.injective h4; omega, h2 i hi j h3]

/-- Every tournament with `k` vertices has one of the codes in `l` after a relabelling. -/
def Complete (k : ℕ) (l : List ℕ) : Prop :=
  ∀ b, Tour b → ∃ c ∈ l, ∃ e, Rel k e ∧ ∀ i < k, ∀ j < k, arc c i j = b (e i) (e j)

theorem complete_zero : Complete 0 [0] := fun _ _ =>
  ⟨0, List.mem_singleton_self 0, Equiv.refl ℕ, rel_refl 0, fun i hi => absurd hi (by omega)⟩

theorem stepsOK_mem {X len : ℕ} {l : List ℕ} : ∀ {zs : List ℕ}, stepsOK k X len l zs = true →
    ∀ c ∈ l, ∃ z, stepOK k X len c z = true := by
  induction l with
  | nil => intro zs _ c hc; exact absurd hc List.not_mem_nil
  | cons c l ih =>
    intro zs h
    cases zs with
    | nil => exact absurd h (by simp [stepsOK])
    | cons z zs =>
      have e : stepsOK k X len (c :: l) (z :: zs) =
        (stepOK k X len c z && stepsOK k X len l zs) := and_eq _ _
      rw [e, Bool.and_eq_true] at h
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | h1
      · exact ⟨z, h.1⟩
      · exact ih h.2 c' h1

theorem half_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + (k + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]

theorem half_mono (h : i ≤ j) : i * (i - 1) / 2 ≤ j * (j - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem Complete.step {l l' : List ℕ} (h : Complete k l)
    (hl' : smallOK l' = true)
    (h' : ∀ c ∈ l, ∃ z, stepOK k (pack l') l'.length c z = true) : Complete (k + 1) l' := by
  intro b hb
  obtain ⟨c, hc, e, he, hce⟩ := h b hb
  obtain ⟨z, hz⟩ := h' c hc
  obtain ⟨hr, hr'⟩ := mask_spec k fun i => b (e i) k
  set r := mask k fun i => b (e i) k
  set N := 2 ^ (k * (k - 1) / 2) with hN
  have e1 : stepOK k (pack l') l'.length c z = (Nat.blt c N && allLt (2 ^ k) fun r =>
    (Nat.blt ((z >>> (30 * r)) % 2 ^ 30 % 512) l'.length) &&'
      iso (k + 1) (entry (pack l') ((z >>> (30 * r)) % 2 ^ 30 % 512)) (c + r * N)
        ((z >>> (30 * r)) % 2 ^ 30 / 512)) := and_eq _ _
  rw [e1, Bool.and_eq_true, blt_iff, allLt_iff] at hz
  have h1 := hz.2 r hr
  rw [and_eq, Bool.and_eq_true, blt_iff] at h1
  have hc' := entry_mem ((smallOK_iff l').1 hl') h1.1
  have h1 := h1.2
  set c' := entry (pack l') ((z >>> (30 * r)) % 2 ^ 30 % 512)
  obtain ⟨e', he', hce'⟩ := iso_sound h1
  -- the code `c + r N` belongs to `b` relabelled by `e`
  have h2 : ∀ j < k + 1, ∀ i < j, arc (c + r * N) i j = b (e i) (e j) := fun j hj i hi => by
    rw [arc, ite_eq_left hi, add_comm, mul_comm, hN, Nat.testBit_two_pow_mul_add _ hz.1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h3 | rfl
    · have h4 := half_succ j
      have h5 := half_mono (i := j + 1) (j := k) h3
      rw [Nat.add_sub_cancel] at h5
      rw [ite_eq_left (by omega), ← hce i (by omega) j h3, arc, ite_eq_left hi]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hr' i hi, he j le_rfl]
  have h3 : ∀ i < k + 1, ∀ j < k + 1, arc (c + r * N) i j = b (e i) (e j) := fun i hi j hj => by
    rcases lt_trichotomy i j with h3 | rfl | h3
    · exact h2 j hj i h3
    · rw [(tour_arc _).irrefl, hb.irrefl]
    · rw [(tour_arc _).anti _ _ (by omega), hb.anti _ _ fun h4 => by
        have := e.injective h4; omega, h2 i hi j h3]
  refine ⟨c', hc', e'.trans e, (he.mono (by omega)).comp he', fun i hi j hj => ?_⟩
  rw [hce' i hi j hj, h3 _ ((he'.lt i).2 hi) _ ((he'.lt j).2 hj)]; rfl

/-- From a complete list for `k` vertices, sorted into the classes `f 0, …, f n`, to one for `k + 1`
vertices; `g` contains the certificates. -/
theorem Complete.next {f g : ℕ → List ℕ} {l' : List ℕ} (h : Complete k (upTo f n))
    (hl' : smallOK l' = true)
    (h' : ∀ a ≤ n, stepsOK k (pack l') l'.length (f a) (g a) = true) : Complete (k + 1) l' :=
  h.step hl' fun c hc => by
    obtain ⟨a, ha, h1⟩ := mem_upTo.1 hc
    exact stepsOK_mem (h' a ha) c h1

end Slater
