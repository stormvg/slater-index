module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# The largest Slater index of a tournament with `n` vertices for all `n ≤ 15`

A *tournament* is a directed graph with exactly one arc between any two vertices; `x` *beats* `y` if
this arc goes from `x` to `y`.  The *Slater index* of a tournament is the least number of arcs that
have to be reversed to make it transitive.  It is also the least number of arcs that disagree with a
ranking of the vertices (Slater 1961), and the size of a minimum feedback arc set.  Let `I(n)` be the
largest Slater index of a tournament with `n` vertices, sequence A003141 of the OEIS.  The theorem
below gives `I(n)` for all `n ≤ 15`.

The values for `n ≤ 13` are due to Reid (1969), Bermond (1972) and Hardouin Duparc (1975).  For
`n = 14` and `n = 15` Hardouin Duparc proved `31 ≤ I(14) ≤ 32` and `38 ≤ I(15) ≤ 39`, and these are
also the bounds in the survey of Charon and Hudry (2010).  By the theorem, `I(14) = 31` and
`I(15) = 38`.  So the conjecture `I(2p+1) = I(2p) + p` of Bermond (1972) also holds for `p = 7`.

The exact references are in `formalization.yaml`, an outline of the proof is in `README.md`.
-/

@[expose] public section

namespace Slater

/-- A tournament on the vertex set `V`: between any two different vertices there is exactly one
arc. -/
structure Tournament (V : Type*) where
  /-- `T.Beats x y`: the arc between `x` and `y` goes from `x` to `y`. -/
  Beats : V → V → Prop
  /-- No vertex beats itself. -/
  irrefl : ∀ x, ¬ Beats x x
  /-- Of two different vertices exactly one beats the other. -/
  total : ∀ x y, x ≠ y → (Beats x y ↔ ¬ Beats y x)

/-- A tournament is transitive if `x` beats `z` whenever `x` beats `y` and `y` beats `z`; in other
words, if its arcs come from a linear order of the vertices. -/
def Tournament.IsTransitive {V : Type*} (T : Tournament V) : Prop :=
  ∀ x y z, T.Beats x y → T.Beats y z → T.Beats x z

/-- The arcs of `T` that are directed the other way in `T'`. -/
def Tournament.reversedArcs {V : Type*} (T T' : Tournament V) : Set (V × V) :=
  {a | T.Beats a.1 a.2 ∧ T'.Beats a.2 a.1}

/-- The Slater index of `T`: the least number of arcs whose reversal turns `T` into a transitive
tournament.  The definition is meant for finite `V`.  Then `Set.ncard` is the number of elements,
and there is a transitive tournament on `V`, so that `sInf` is the least element of a nonempty set
of natural numbers. -/
noncomputable def Tournament.slaterIndex {V : Type*} (T : Tournament V) : ℕ :=
  sInf {k | ∃ T' : Tournament V, T'.IsTransitive ∧ (T.reversedArcs T').ncard = k}

/-- The largest Slater index of a tournament with `n` vertices, for `n = 0, 1, …, 15`: entry `n` of
the list (counted from `0`) is the Slater index of some tournament on the vertex set `Fin n`, and no
tournament on `Fin n` has a larger one.  In particular the largest Slater index is 31 for 14 vertices
and 38 for 15 vertices. -/
theorem largest_slaterIndex (n : Fin 16) :
    IsGreatest {k | ∃ T : Tournament (Fin n), T.slaterIndex = k}
      (![0, 0, 0, 1, 1, 3, 4, 7, 8, 12, 15, 20, 22, 28, 31, 38] n) := by
  sorry

end Slater
