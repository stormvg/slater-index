module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card

/-!
# Tournaments and their Slater index

The same four definitions stand in `Challenge.lean`, together with the final statement.  To know what
has been proved it is enough to read that file.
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

end Slater
