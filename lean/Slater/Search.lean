module

public import Slater.Tables

/-!
# The search is sound

If the checker answers `true` for the codes `P` and `Q`, then no tournament with these two halves,
in which the vertices of `P` have at most `q - 1` losses, needs `t` backward arcs or more.
-/

@[expose] public section

namespace Slater

open Finset

variable {m n q t d j k P FP F E B : ℕ} {f g fp : ℕ → ℕ} {b : ℕ → ℕ → Bool} {C : List ℕ}
  {I : ℕ → ℕ}

theorem cnt_add_range (q d : ℕ) (p : ℕ → Bool) :
    cnt (q + d) p = cnt q p + cnt d fun i => p (q + i) := by
  rw [cnt, sum_range_add]; rfl

/-- Changing one place changes a count by at most one. -/
theorem cnt_le_succ {p p' : ℕ → Bool} (j : ℕ) (h : ∀ i, i ≠ j → p i = p' i) (m : ℕ) :
    cnt m p ≤ cnt m p' + 1 := by
  have e : ∀ m, cnt m p ≤ cnt m p' + if j < m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp [cnt]
    | succ m ih =>
      rw [cnt_succ, cnt_succ]
      by_cases hm : m = j
      · subst hm
        have := (p m).toNat_le
        rw [ite_eq_right (lt_irrefl m)] at ih
        rw [ite_eq_left (Nat.lt_succ_self m)]
        omega
      · rw [h m hm]
        split_ifs at ih ⊢ <;> omega
  refine (e m).trans ?_
  split_ifs <;> omega

/-! ### Distances -/

/-- After all steps, byte `I` is at least the best byte `S` plus the distance from `S` to `I`. -/
theorem dist_eq (hB : B ≤ 127) (h : ∀ S < 2 ^ q, f S ≤ B) :
    ∃ D, dist q (enc (2 ^ q) f) = enc (2 ^ q) D ∧ (∀ I < 2 ^ q, D I ≤ B) ∧
      ∀ I < 2 ^ q, ∃ S < 2 ^ q, f S + (cnt q fun i => S.testBit i ^^ I.testBit i) ≤ D I := by
  have key : ∀ k ≤ q, ∃ D, (Nat.rec (enc (2 ^ q) f)
      (fun j Y => pmin (ones q) Y (swap q j Y + ones q)) k : ℕ) = enc (2 ^ q) D ∧
      (∀ I < 2 ^ q, D I ≤ B) ∧
      ∀ I < 2 ^ q, ∃ S < 2 ^ q, f S + (cnt q fun i => S.testBit i ^^ I.testBit i) ≤ D I := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨f, rfl, h, fun I hI => ⟨I, hI, ?_⟩⟩
      have : (cnt q fun i => I.testBit i ^^ I.testBit i) = 0 := by simp [cnt]
      omega
    | succ k ih =>
      intro hk
      obtain ⟨D, hD, h1, h2⟩ := ih (by omega)
      have h3 : ∀ I < 2 ^ q, D (I ^^^ 2 ^ k) ≤ B := fun I hI => h1 _ (xor_two_pow_lt hI hk)
      refine ⟨fun I => min (D I) (D (I ^^^ 2 ^ k) + 1), ?_, fun I hI => ?_, fun I hI => ?_⟩
      · show pmin (ones q) (Nat.rec (enc (2 ^ q) f)
          (fun j Y => pmin (ones q) Y (swap q j Y + ones q)) k) (swap q k (Nat.rec (enc (2 ^ q) f)
          (fun j Y => pmin (ones q) Y (swap q j Y + ones q)) k) + ones q) = _
        rw [hD, swap_eq (fun S hS => by have := h1 S hS; omega) hk]
        have := add_const (m := q) (f := fun S => D (S ^^^ 2 ^ k)) 1
        rw [one_mul] at this
        rw [this, pmin_eq (fun S hS => by have := h1 S hS; omega) fun S hS => by
          have := h3 S hS; omega]
      · exact (min_le_left _ _).trans (h1 I hI)
      · rcases le_total (D I) (D (I ^^^ 2 ^ k) + 1) with h4 | h4
        · obtain ⟨S, hS, h5⟩ := h2 I hI
          exact ⟨S, hS, by beta_reduce; rwa [min_eq_left h4]⟩
        · obtain ⟨S, hS, h5⟩ := h2 _ (xor_two_pow_lt hI hk)
          refine ⟨S, hS, ?_⟩
          have h6 := cnt_le_succ (p := fun i => S.testBit i ^^ I.testBit i)
            (p' := fun i => S.testBit i ^^ (I ^^^ 2 ^ k).testBit i) k
            (fun i hi => by rw [testBit_xor_two_pow_ne hi]) q
          beta_reduce
          rw [min_eq_right h4]
          omega
  exact key q le_rfl

/-- The vertices from `q` on have a known relation to the new vertex. -/
theorem fold_eq (W : ℕ) (hB : B ≤ 127) (d : ℕ) : ∀ f : ℕ → ℕ, (∀ S < 2 ^ (q + d), f S + d ≤ B) →
    ∃ g, fold q W d (enc (2 ^ (q + d)) f) = enc (2 ^ q) g ∧ (∀ I < 2 ^ q, g I ≤ B) ∧
      ∀ I < 2 ^ q, ∃ S < 2 ^ (q + d), (∀ i < q, S.testBit i = I.testBit i) ∧
        f S + (cnt d fun i => S.testBit (q + i) ^^ W.testBit i) ≤ g I := by
  induction d with
  | zero => exact fun f h => ⟨f, rfl, h, fun I hI => ⟨I, hI, fun _ _ => rfl, by simp [cnt]⟩⟩
  | succ d ih =>
    intro f h
    have hlow : ∀ S < 2 ^ (q + d), f S + (d + 1) ≤ B := fun S hS =>
      h S (lt_trans hS (Nat.pow_lt_pow_right (by norm_num) (by omega)))
    have hhigh : ∀ S < 2 ^ (q + d), f (S + 2 ^ (q + d)) + (d + 1) ≤ B := fun S hS =>
      h _ (by rw [← add_assoc, pow_succ]; omega)
    have h1 := (W.testBit d).toNat_le
    have h2 := (!W.testBit d).toNat_le
    have e : fold q W (d + 1) (enc (2 ^ (q + (d + 1))) f) = fold q W d (enc (2 ^ (q + d)) fun S =>
        min (f S + (W.testBit d).toNat) (f (S + 2 ^ (q + d)) + (!W.testBit d).toNat)) := by
      have e1 : ∀ X, fold q W (d + 1) X = fold q W d (pmin (ones (q + d))
        (X % 2 ^ (8 * 2 ^ (q + d)) + bit W d * ones (q + d))
        (X >>> (8 * 2 ^ (q + d)) + nbit W d * ones (q + d))) := fun _ => rfl
      have hf : ∀ S < 2 ^ (q + d + 1), f S < 256 := fun S hS => by have := h S hS; omega
      rw [e1, ← add_assoc, enc_low hf, enc_high hf, add_const, add_const, bit_eq, nbit_eq,
        pmin_eq (fun S hS => by have := hlow S hS; omega) fun S hS => by
          have := hhigh S hS; omega]
    obtain ⟨g, hg, h3, h4⟩ := ih (fun S => min (f S + (W.testBit d).toNat)
        (f (S + 2 ^ (q + d)) + (!W.testBit d).toNat)) (fun S hS => by
      have h5 := hlow S hS
      have h6 := min_le_left (f S + (W.testBit d).toNat)
        (f (S + 2 ^ (q + d)) + (!W.testBit d).toNat)
      omega)
    refine ⟨g, by rw [e, hg], h3, fun I hI => ?_⟩
    obtain ⟨S, hS, h5, h6⟩ := h4 I hI
    have hS' : S.testBit (q + d) = false := Nat.testBit_lt_two_pow hS
    rcases le_total (f S + (W.testBit d).toNat) (f (S + 2 ^ (q + d)) + (!W.testBit d).toNat)
      with h7 | h7
    · rw [min_eq_left h7] at h6
      refine ⟨S, lt_trans hS (Nat.pow_lt_pow_right (by norm_num) (by omega)), h5, ?_⟩
      rw [cnt_succ, hS', Bool.false_xor]; omega
    · rw [min_eq_right h7] at h6
      have h8 : ∀ i, i ≠ q + d → (S + 2 ^ (q + d)).testBit i = S.testBit i := fun i hi => by
        rw [testBit_add_pow hS]; simp [hi]
      refine ⟨S + 2 ^ (q + d), by rw [← add_assoc, pow_succ]; omega,
        fun i hi => by rw [h8 i (by omega), h5 i hi], ?_⟩
      have h9 : (S + 2 ^ (q + d)).testBit (q + d) = true := by rw [testBit_add_pow hS]; simp
      rw [cnt_succ, h9, Bool.true_xor,
        cnt_congr fun i hi => by rw [h8 (q + i) (by omega)]]
      omega

theorem Inv.lane_le (h : Inv b m F E C) (hm : m ≤ 15) :
    ∃ f, F = enc (2 ^ m) f ∧ ∀ S < 2 ^ m, Ord b S (f S) ∧ f S ≤ 105 := by
  obtain ⟨f, hF, hf⟩ := h.f
  refine ⟨f, hF, fun S hS => ⟨hf S hS, ?_⟩⟩
  have h1 := (hf S hS).le hS
  have h3 : m * m ≤ 15 * m := Nat.mul_le_mul_right _ hm
  omega

/-- All splits of the first `m` vertices. -/
theorem splits_eq (h : Inv b m F E C) (hm : m ≤ 15) :
    ∃ f, splits m F E = enc (2 ^ m) f ∧ ∀ S < 2 ^ m, f S ≤ 105 ∧ ∃ c₁ c₂, Ord b S c₁ ∧
      Ord b (S ^^^ (2 ^ m - 1)) c₂ ∧ f S = c₁ + c₂ + cross b m S := by
  obtain ⟨f, rfl, hf⟩ := h.lane_le hm
  have e : ∀ F E, splits m F E = F + rev m F + E := fun _ _ => rfl
  rw [e, rev_eq fun S hS => by have := (hf S hS).2; omega, h.e, enc_add, enc_add]
  refine ⟨_, rfl, fun S hS => ⟨?_, _, _, (hf S hS).1, (hf _ (compl_lt hS)).1, rfl⟩⟩
  have h1 := ((hf S hS).1.join (hf _ (compl_lt hS)).1 hS).le
    (Nat.sub_lt (by positivity) (by norm_num))
  have h3 : m * m ≤ 15 * m := Nat.mul_le_mul_right _ hm
  omega

/-- What the checker computes for a further vertex `p` bounds the backward arcs of an order of
the first `q + d` vertices and `p`. -/
theorem insert_eq (hb : Tour b) (h : Inv b (q + d) F E C) (hq : q ≤ 7) (hd : d ≤ 7) {p I W : ℕ}
    (hp : q + d ≤ p) (hI : I < 2 ^ q) (hIb : ∀ i < q, I.testBit i = b i p)
    (hW : ∀ i < d, W.testBit i = b (q + i) p) :
    ∃ D, dist q (fold q W d (splits (q + d) F E)) = enc (2 ^ q) D ∧ (∀ J < 2 ^ q, D J ≤ 127) ∧
      ∃ w ≤ D I, Ord b ((2 ^ (q + d) - 1) ^^^ 2 ^ p) w := by
  obtain ⟨f, hf, hf'⟩ := splits_eq h (by omega)
  obtain ⟨g, hg, hg', hg''⟩ := fold_eq (q := q) W le_rfl d f fun S hS => by
    have := (hf' S hS).1; omega
  obtain ⟨D, hD, hD', hD''⟩ := dist_eq le_rfl hg'
  refine ⟨D, by rw [hf, hg, hD], hD', ?_⟩
  obtain ⟨S, hS, h1⟩ := hD'' I hI
  obtain ⟨T, hT, h2, h3⟩ := hg'' S hS
  obtain ⟨_, c₁, c₂, hc₁, hc₂, h4⟩ := hf' T hT
  refine ⟨_, ?_, hc₁.insert hb hc₂ hT hp⟩
  rw [← h4, cnt_add_range, cnt_congr fun i hi => by rw [h2 i hi, ← hIb i hi],
    cnt_congr (m := d) fun i hi => by rw [← hW i hi]]
  omega

/-! ### The bound from putting low vertices first -/

/-- `b` is a tournament on `q + q` vertices in which the vertices `q, …, 2 q - 1` have at most
`q - 1` losses each and form the tournament with code `P`; every order has at least `t`
backward arcs. -/
structure Low (q t : ℕ) (b : ℕ → ℕ → Bool) (P : ℕ) : Prop where
  tour : Tour b
  hq : q ≤ 7
  row : ∀ j < q, ∀ i < j, (row P j).testBit i = b (q + i) (q + j)
  low : ∀ j < q, (cnt (q + q) fun i => b i (q + j)) ≤ q - 1
  bad : ∀ c, Ord b (2 ^ (q + q) - 1) c → t ≤ c

theorem testBit_rest (i : ℕ) : (rest q d j).testBit i =
    ((decide (i < q) ^^ decide (i < d)) ^^ decide (j = i)) := by
  have e : rest q d j = (2 ^ q - 1) ^^^ (2 ^ d - 1) ^^^ 2 ^ j := rfl
  rw [e, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow]

theorem rest_lt (hd : d ≤ q) (hj : j < q) : rest q d j < 2 ^ q := by
  have e : rest q d j = (2 ^ q - 1) ^^^ (2 ^ d - 1) ^^^ 2 ^ j := rfl
  have h : 0 < 2 ^ q := by positivity
  have h' : 0 < 2 ^ d := by positivity
  have h'' := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hd
  rw [e]
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (by omega) (by omega))
    (Nat.pow_lt_pow_right (by norm_num) hj)

theorem cnt_rest (hdj : d ≤ j) (hj : j < q) : cnt q (rest q d j).testBit = q - 1 - d := by
  have h1 : cnt q (fun i => decide (i < d)) = d := by
    rw [cnt_of_le (m := d) (by omega) fun i hi _ => decide_eq_false (by omega),
      cnt_congr (q := fun _ => true) fun i hi => decide_eq_true hi, cnt_true]
  have h2 : cnt q (fun i => decide (j = i)) = 1 := by
    rw [cnt, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (mem_range.2 hj) h
  have h3 : cnt q (rest q d j).testBit + cnt q (fun i => decide (i < d)) +
      cnt q (fun i => decide (j = i)) = cnt q fun _ => true := by
    simp only [cnt, ← sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [testBit_rest, decide_eq_true hi]
    by_cases h4 : i < d
    · simp [h4, show ¬ j = i by omega]
    · by_cases h5 : j = i <;> simp [h4, h5]
  rw [h1, h2, cnt_true] at h3
  omega

/-- If the vertices of `rest q d j` are put first, the remaining ones need many backward arcs. -/
theorem Low.bound (h : Low q t b P) (hdj : d ≤ j) (hj : j < q) {r w : ℕ}
    (hr : Ord (fun i j => b (q + i) (q + j)) (rest q d j) r)
    (hw : Ord b ((2 ^ (q + d) - 1) ^^^ 2 ^ (q + j)) w) :
    t + (q - 1 - d) * (q - 1 - d - 1) / 2 ≤ r + w + (q - 1) * (q - 1 - d) := by
  have e1 : ∀ i, (rest q d j <<< q).testBit i = (decide (q ≤ i) && (rest q d j).testBit (i - q)) :=
    fun i => Nat.testBit_shiftLeft _
  have e2 : ∀ i, ((2 ^ (q + d) - 1) ^^^ 2 ^ (q + j)).testBit i =
      (decide (i < q + d) ^^ decide (q + j = i)) := fun i => by
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  have e3 : cnt (q + q) (rest q d j <<< q).testBit = q - 1 - d := by
    rw [cnt_add_range, ← cnt_rest hdj hj, cnt_congr (q := fun _ => false) fun i hi => by
      rw [e1, decide_eq_false (by omega), Bool.false_and]]
    have : cnt q (fun _ => false) = 0 := by simp [cnt]
    rw [this, zero_add]
    exact cnt_congr fun i _ => by rw [e1, decide_eq_true (by omega), Bool.true_and]; congr 1; omega
  obtain ⟨c, hc, h1⟩ := Ord.lowFirst (N := q + q) (h := q - 1) h.tour hr.shift hw
    (fun i => by
      rw [e1, e2, testBit_rest]
      by_cases h2 : q ≤ i
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
        rw [Nat.add_sub_cancel_left]
        by_cases h3 : i < d
        · simp [h3, show i < q by omega, show ¬ j = i by omega]
        · by_cases h4 : j = i
          · subst h4; simp [h3, hj]
          · by_cases h5 : i < q <;> simp [h3, h4, h5]
      · simp [h2, show i < q + d by omega, show ¬ q + j = i by omega, show i < q + q by omega])
    (fun i h2 => by
      rw [e1, testBit_rest, Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨h2, h3⟩ := h2
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [Nat.add_sub_cancel_left] at h3
      rw [e2]
      by_cases h4 : i < d
      · simp [h4, show i < q by omega, show ¬ j = i by omega] at h3
      · by_cases h5 : j = i
        · subst h5; simp [h4, hj] at h3
        · simp [h4, h5])
    (fun x hx h2 => by
      rw [e1, Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h2.1
      exact h.low x (by omega))
  rw [e3] at h1
  have := h.bad c hc
  omega

/-! ### Candidate rows -/

/-- `I j` is the set of the first `q` vertices that beat `q + j`. -/
def IsRow (q : ℕ) (b : ℕ → ℕ → Bool) (I : ℕ → ℕ) : Prop :=
  ∀ j < q, I j < 2 ^ q ∧ ∀ i < q, (I j).testBit i = b i (q + j)

/-- The true rows of the vertices `j, j + 1, …` are among the candidates `cs`. -/
def Cand (I : ℕ → ℕ) : List ℕ → ℕ → Prop
  | [], _ => True
  | c :: cs, j => c.testBit (8 * I j + 7) = true ∧ Cand I cs (j + 1)

theorem ne_zero_of_testBit {x i : ℕ} (h : x.testBit i = true) : Nat.beq x 0 = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]
  rintro rfl
  simp at h

/-- One look at a vertex that is still to be placed keeps its true row. -/
theorem Low.keep (h : Low q t b P) (hI : IsRow q b I) (hF : FP = enc (2 ^ q) fp)
    (hfp : ∀ R < 2 ^ q, Ord (fun i j => b (q + i) (q + j)) R (fp R) ∧ fp R ≤ 105)
    (hInv : Inv b (q + d) F E C) (hdj : d ≤ j) (hj : j < q) {W c : ℕ}
    (hW : ∀ i < d, W.testBit i = b (q + i) (q + j)) (hc : c.testBit (8 * I j + 7) = true) :
    (c &&& (dist q (fold q W d (splits (q + d) F E)) +
      thr q t FP (rest q d j) (q - 1 - d) * ones q)).testBit (8 * I j + 7) = true := by
  obtain ⟨D, hD, hD', w, hw, how⟩ := insert_eq (d := d) h.tour hInv h.hq (by have := h.hq; omega)
    (Nat.add_le_add_left hdj q) (hI j hj).1 (hI j hj).2 hW
  have hR := rest_lt (d := d) (by omega) hj
  have h1 := h.bound hdj hj (hfp _ hR).1 how
  have e : thr q t FP (rest q d j) (q - 1 - d) = 128 - (t + (q - 1 - d) * (q - 1 - d - 1) / 2 -
      (q - 1) * (q - 1 - d) - lane FP (rest q d j)) := rfl
  have h2 := hD' _ (hI j hj).1
  rw [Nat.testBit_and, hc, hD, add_const, testBit_enc (fun S hS => by have := hD' S hS; omega)]
  have h3 : (8 * I j + 7) / 8 = I j := by omega
  have h4 : (8 * I j + 7) % 8 = 7 := by omega
  rw [h3, h4, decide_eq_true (hI j hj).1, testBit_seven (by omega), Bool.true_and, Bool.true_and,
    decide_eq_true_eq, e, hF, lane_eq (fun S hS => by have := (hfp S hS).2; omega) hR]
  omega

/-- Updating all candidate lists keeps all true rows. -/
theorem Low.filt (h : Low q t b P) (hI : IsRow q b I) (hF : FP = enc (2 ^ q) fp)
    (hfp : ∀ R < 2 ^ q, Ord (fun i j => b (q + i) (q + j)) R (fp R) ∧ fp R ≤ 105)
    (hInv : Inv b (q + d) F E C) (cs : List ℕ) : ∀ (j : ℕ) (cont : List ℕ → Bool), d ≤ j →
    j + cs.length = q → Cand I cs j → filt q t P FP d (splits (q + d) F E) cs j cont = true →
    ∃ cs', cs'.length = cs.length ∧ Cand I cs' j ∧ cont cs' = true := by
  induction cs with
  | nil => exact fun j cont _ _ _ hcont => ⟨[], rfl, trivial, hcont⟩
  | cons c cs ih =>
    intro j cont hdj hj hc hcont
    rw [List.length_cons] at hj
    have h1 := h.keep hI hF hfp hInv hdj (by omega) (W := Slater.row P j)
      (fun i hi => h.row j (by omega) i (by omega)) hc.1
    have e : Slater.filt q t P FP d (splits (q + d) F E) (c :: cs) j cont =
      (Nat.beq (c &&& (dist q (fold q (Slater.row P j) d (splits (q + d) F E)) +
        thr q t FP (rest q d j) (q - 1 - d) * ones q)) 0 ||
       Slater.filt q t P FP d (splits (q + d) F E) cs (j + 1) (fun l => cont
        ((c &&& (dist q (fold q (Slater.row P j) d (splits (q + d) F E)) +
        thr q t FP (rest q d j) (q - 1 - d) * ones q)) :: l))) := rfl
    rw [e, ne_zero_of_testBit h1, Bool.false_or] at hcont
    obtain ⟨cs', h2, h3, h4⟩ := ih (j + 1) _ (by omega) (by omega) hc.2 hcont
    exact ⟨_ :: cs', by rw [List.length_cons, h2, List.length_cons], ⟨h1, h3⟩, h4⟩

/-! ### The search -/

theorem allb_sound (f : ℕ → Bool) (k : ℕ) : ∀ base c I : ℕ, I < 2 ^ k →
    c.testBit (8 * I + 7) = true → allb f k base c = true → f (base + I) = true := by
  induction k with
  | zero =>
    intro base c I hI _ h
    obtain rfl : I = 0 := by simpa using hI
    exact h
  | succ k ih =>
    intro base c I hI hc h
    have e : allb f (k + 1) base c =
      ((Nat.beq (c % 2 ^ (8 * 2 ^ k)) 0 || allb f k base (c % 2 ^ (8 * 2 ^ k))) &&
       (Nat.beq (c >>> (8 * 2 ^ k)) 0 || allb f k (base + 2 ^ k) (c >>> (8 * 2 ^ k)))) := rfl
    rw [e, Bool.and_eq_true] at h
    by_cases hIk : I < 2 ^ k
    · have h1 : (c % 2 ^ (8 * 2 ^ k)).testBit (8 * I + 7) = true := by
        rw [Nat.testBit_mod_two_pow, hc, decide_eq_true (by omega)]; rfl
      have h2 := h.1
      rw [ne_zero_of_testBit h1, Bool.false_or] at h2
      exact ih _ _ _ hIk h1 h2
    · obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hIk)
      have h1 : (c >>> (8 * 2 ^ k)).testBit (8 * J + 7) = true := by
        rw [Nat.testBit_shiftRight, ← hc]; congr 1; ring
      have h2 := h.2
      rw [ne_zero_of_testBit h1, Bool.false_or] at h2
      have h3 := ih _ _ J (by rw [pow_succ] at hI; omega) h1 h2
      rwa [add_assoc] at h3

theorem Low.search (h : Low q t b P) (hI : IsRow q b I) (hF : FP = enc (2 ^ q) fp)
    (hfp : ∀ R < 2 ^ q, Ord (fun i j => b (q + i) (q + j)) R (fp R) ∧ fp R ≤ 105)
    (k : ℕ) : ∀ (j F E : ℕ) (C cs : List ℕ), j + k = q → Inv b (q + j) F E C → cs.length = k →
    Cand I cs j → search q t P FP k F E C cs = true → False := by
  induction k with
  | zero => intro j F E C cs _ _ _ _ h1; exact absurd h1 (by simp [Slater.search])
  | succ k ih =>
    intro j F E C cs hj hInv hlen hc h1
    match cs, hlen, hc, h1 with
    | c :: cs, hlen, hc, h1 =>
      have hq := h.hq
      rw [List.length_cons] at hlen
      have e : Slater.search q t P FP (k + 1) F E C (c :: cs) =
        allb (fun I => Slater.filt q t P FP (q - k)
          (splits (q + q - 1 - k + 1)
            (newF 2 (q + q - 1 - k) (I + Slater.row P (q - 1 - k) * 2 ^ q) F C)
            (newE (q + q - 1 - k) (I + Slater.row P (q - 1 - k) * 2 ^ q) E)) cs (q - k)
          (fun l => Slater.search q t P FP k
            (newF 2 (q + q - 1 - k) (I + Slater.row P (q - 1 - k) * 2 ^ q) F C)
            (newE (q + q - 1 - k) (I + Slater.row P (q - 1 - k) * 2 ^ q) E)
            (newC (q + q - 1 - k) (I + Slater.row P (q - 1 - k) * 2 ^ q) C) l)) q 0 c := rfl
      rw [e, show q + q - 1 - k = q + j by omega, show q - 1 - k = j by omega,
        show q - k = j + 1 by omega] at h1
      have h2 := allb_sound _ q 0 c (I j) (hI j (by omega)).1 hc.1 h1
      rw [zero_add] at h2
      have hr : ∀ i < q + j, (I j + Slater.row P j * 2 ^ q).testBit i = b i (q + j) := by
        intro i hi
        rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ (hI j (by omega)).1]
        split_ifs with h3
        · exact (hI j (by omega)).2 i h3
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h3)
          rw [Nat.add_sub_cancel_left, h.row j (by omega) i (by omega)]
      have hInv' := hInv.new h.tour (by omega) hr 2
      obtain ⟨cs', h4, h5, h6⟩ := h.filt hI hF hfp hInv' cs (j + 1) _ le_rfl (by omega) hc.2 h2
      exact ih (j + 1) _ _ _ cs' (by omega) hInv' (by omega) h5 h6

/-! ### Starting the search -/

theorem buildF_inv (hb : Tour b) (R code n : ℕ) (hn : n ≤ 15)
    (h : ∀ j < n, ∀ i < j, (row code j).testBit i = b i j) :
    Inv b n (buildF R code n).1 (buildF R code n).2.1 (buildF R code n).2.2 := by
  induction n with
  | zero => exact Inv.zero b
  | succ n ih =>
    exact (ih (by omega) fun j hj => h j (by omega)).new hb (by omega) (h n (by omega)) R

/-- The first candidate lists contain all true rows. -/
theorem Low.init (h : Low q t b P) (hI : IsRow q b I) (hF : FP = enc (2 ^ q) fp)
    (hfp : ∀ R < 2 ^ q, Ord (fun i j => b (q + i) (q + j)) R (fp R) ∧ fp R ≤ 105)
    (hInv : Inv b q F E C) (k : ℕ) : ∀ j, j + k = q →
    (init q t FP (dist q (splits q F E)) ((List.range' j k).map fun y =>
      enc (2 ^ q) (ctab (fun i j => b (q + i) (q + j)) q y)) j).length = k ∧
    Cand I (init q t FP (dist q (splits q F E)) ((List.range' j k).map fun y =>
      enc (2 ^ q) (ctab (fun i j => b (q + i) (q + j)) q y)) j) j := by
  have hq := h.hq
  have h2q : 0 < 2 ^ q := by positivity
  induction k with
  | zero => exact fun j _ => ⟨rfl, trivial⟩
  | succ k ih =>
    intro j hj
    obtain ⟨h1, h2⟩ := ih (j + 1) (by omega)
    rw [List.range'_succ, List.map_cons]
    set b' : ℕ → ℕ → Bool := fun i j => b (q + i) (q + j) with hb'
    have e : ∀ c cs, Slater.init q t FP (dist q (splits q F E)) (c :: cs) j =
      ((dist q (splits q F E) + thr q t FP (rest q 0 j) (q - 1) * ones q) &&&
        (((127 + q - lane c (2 ^ q - 1)) * ones q - pcr (2 ^ q - 1) q) &&& ones q * 128)) ::
        Slater.init q t FP (dist q (splits q F E)) cs (j + 1) := fun _ _ => rfl
    rw [e]
    refine ⟨by rw [List.length_cons, h1], ?_, h2⟩
    -- the bound on the index
    have h3 := h.keep (d := 0) (W := 0) (c := 2 ^ (8 * I j + 7)) hI hF hfp hInv (Nat.zero_le j)
      (by omega) (fun i hi => absurd hi (by omega)) (by rw [Nat.testBit_two_pow]; simp)
    rw [Nat.testBit_and, Bool.and_eq_true] at h3
    -- the bound on the number of losses
    obtain ⟨hIj, hIb⟩ := hI j (by omega)
    have hc : ∀ S < 2 ^ q, ctab b' q j S < 256 := fun S _ => by
      have := cnt_le q fun i => S.testBit i && b' i j
      rw [ctab]; split_ifs <;> omega
    have hin : lane (enc (2 ^ q) (ctab b' q j)) (2 ^ q - 1) = cnt q fun i => b' i j := by
      rw [lane_eq hc (by omega), ctab, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
      simp only [↓reduceIte, zero_add]
      exact cnt_congr fun i hi => by
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]
    have hlow := h.low j (by omega)
    rw [cnt_add_range, cnt_congr fun i hi => (hIb i hi).symm] at hlow
    have h4 := cnt_le q fun i => b' i j
    have h5 : ∀ S : ℕ, (cnt q fun i => (2 ^ q - 1).testBit i && S.testBit i) = cnt q S.testBit :=
      fun S => cnt_congr fun i hi => by
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]
    have h6 : ((127 + q - lane (enc (2 ^ q) (ctab b' q j)) (2 ^ q - 1)) * ones q -
        pcr (2 ^ q - 1) q) =
        enc (2 ^ q) fun S => (127 + q - cnt q fun i => b' i j) - cnt q S.testBit := by
      rw [hin, pcr_eq, enc_congr fun S _ => h5 S, ones_eq, mul_comm, enc_mul, enc_sub fun S _ => by
        have := cnt_le q S.testBit
        omega]
      exact enc_congr fun S _ => by rw [one_mul]
    rw [h6, ones_eq, enc_mul, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
      ← ones_eq]
    refine ⟨h3.2, ?_, ?_⟩
    · rw [testBit_enc fun S _ => by omega]
      have h7 : (8 * I j + 7) / 8 = I j := by omega
      have h8 : (8 * I j + 7) % 8 = 7 := by omega
      rw [h7, h8, decide_eq_true hIj, testBit_seven (by omega), Bool.true_and, decide_eq_true_eq]
      have : (cnt q fun i => b' i j) = cnt q fun i => b (q + i) (q + j) := rfl
      omega
    · rw [testBit_enc fun S _ => by norm_num]
      have h7 : (8 * I j + 7) / 8 = I j := by omega
      have h8 : (8 * I j + 7) % 8 = 7 := by omega
      rw [h7, h8, decide_eq_true hIj]; rfl

theorem anyz_false {cs : List ℕ} : ∀ {j : ℕ}, Cand I cs j → anyz cs = false := by
  induction cs with
  | nil => exact fun _ => rfl
  | cons c cs ih =>
    intro j h
    have e : anyz (c :: cs) = (Nat.beq c 0 || anyz cs) := rfl
    rw [e, ne_zero_of_testBit h.1, ih h.2]; rfl

/-- The mask of a predicate on `0, …, m - 1`. -/
def mask (m : ℕ) (p : ℕ → Bool) : ℕ := Nat.rec 0 (fun i r => r + (p i).toNat * 2 ^ i) m

theorem mask_spec (m : ℕ) (p : ℕ → Bool) :
    mask m p < 2 ^ m ∧ ∀ i < m, (mask m p).testBit i = p i := by
  induction m with
  | zero => exact ⟨by simp [mask], fun i hi => absurd hi (by omega)⟩
  | succ m ih =>
    have e : mask (m + 1) p = mask m p + (p m).toNat * 2 ^ m := rfl
    rw [e]
    cases hp : p m
    · refine ⟨by rw [pow_succ, Bool.toNat_false]; omega, fun i hi => ?_⟩
      rw [Bool.toNat_false, zero_mul, add_zero]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact ih.2 i h
      · rw [hp, Nat.testBit_lt_two_pow ih.1]
    · refine ⟨by rw [pow_succ, Bool.toNat_true]; omega, fun i hi => ?_⟩
      rw [Bool.toNat_true, one_mul, testBit_add_pow ih.1]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [ih.2 i h]; simp [show i ≠ m by omega]
      · simp [hp]

theorem testBit_cut {lo hi c i : ℕ} (h1 : lo ≤ i) (h2 : i < hi) :
    (cut lo hi c).testBit (8 * i + 7) = c.testBit (8 * i + 7) := by
  have e : cut lo hi c = ((c % 2 ^ (8 * hi)) >>> (8 * lo)) <<< (8 * lo) := rfl
  rw [e, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    show 8 * lo + (8 * i + 7 - 8 * lo) = 8 * i + 7 by omega, decide_eq_true (by omega),
    decide_eq_true (by omega), Bool.true_and, Bool.true_and]

theorem cand_cut {lo hi : ℕ} {cs : List ℕ} (h : Cand I cs 0) (h1 : lo ≤ I 0) (h2 : I 0 < hi) :
    (cutHead lo hi cs).length = cs.length ∧ Cand I (cutHead lo hi cs) 0 := by
  cases cs with
  | nil => exact ⟨rfl, trivial⟩
  | cons c cs =>
    have e : cutHead lo hi (c :: cs) = cut lo hi c :: cs := rfl
    rw [e]
    exact ⟨rfl, by rw [testBit_cut h1 h2]; exact h.1, h.2⟩

/-- **Soundness of the checker**: a pair of halves for which it says `true` does not occur in a
tournament that needs `t` backward arcs. -/
theorem Low.refute (h : Low q t b P) {Q : ℕ} (hq0 : 0 < q)
    (hQ : ∀ j < q, ∀ i < j, (Slater.row Q j).testBit i = b i j) :
    ∃ r < 2 ^ q, ∀ lo hi, lo ≤ r → r < hi → refute q t P Q lo hi = false := by
  have hq := h.hq
  have hP := buildF_inv (h.tour.comap (e := fun i => q + i) fun _ _ h => by simpa using h) q P q
    (by omega) h.row
  have hQ' := buildF_inv h.tour q Q q (by omega) hQ
  obtain ⟨fp, hF, hfp⟩ := hP.lane_le (by omega)
  have hI : IsRow q b fun j => mask q fun i => b i (q + j) := fun j _ => mask_spec _ _
  refine ⟨_, (hI 0 hq0).1, fun lo hi h4 h5 => ?_⟩
  rw [← Bool.not_eq_true]
  intro h1
  obtain ⟨h2, h3⟩ := h.init hI hF hfp hQ' q 0 (by omega)
  rw [← hP.c] at h2 h3
  obtain ⟨h6, h7⟩ := cand_cut h3 h4 h5
  have e : Slater.refute q t P Q lo hi = (anyz (Slater.init q t (buildF q P q).1
      (dist q (splits q (buildF q Q q).1 (buildF q Q q).2.1)) (buildF q P q).2.2 0) ||
    Slater.search q t P (buildF q P q).1 q (buildF q Q q).1 (buildF q Q q).2.1 (buildF q Q q).2.2
      (cutHead lo hi (Slater.init q t (buildF q P q).1
        (dist q (splits q (buildF q Q q).1 (buildF q Q q).2.1)) (buildF q P q).2.2 0))) := rfl
  rw [e, anyz_false h3, Bool.false_or] at h1
  exact h.search hI hF hfp q 0 _ _ _ _ (by omega) hQ' (h6.trans h2) h7 h1

theorem pairsOK_sound {q t : ℕ} {Ps Qs : List ℕ} (h : pairsOK q t Ps Qs = true) :
    ∀ P ∈ Ps, ∀ Q ∈ Qs, Slater.refute q t P Q 0 (2 ^ q) = true := by
  induction Ps with
  | nil => intro P hP; exact absurd hP List.not_mem_nil
  | cons P Ps ih =>
    have e : pairsOK q t (P :: Ps) Qs = (List.rec true
      (fun Q _ ih' => Slater.refute q t P Q 0 (2 ^ q) && ih') Qs && pairsOK q t Ps Qs) := rfl
    rw [e, Bool.and_eq_true] at h
    intro P' hP'
    rcases List.mem_cons.1 hP' with rfl | h1
    · have h2 := h.1
      clear e h ih hP'
      induction Qs with
      | nil => intro Q hQ; exact absurd hQ List.not_mem_nil
      | cons Q Qs ih =>
        rw [Bool.and_eq_true] at h2
        intro Q' hQ'
        rcases List.mem_cons.1 hQ' with rfl | h3
        · exact h2.1
        · exact ih h2.2 Q' h3
    · exact ih h.2 P' h1

end Slater
