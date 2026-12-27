module

public import Slater

/-!
# The theorem of `Challenge.lean` with its proof

The definitions of `Challenge.lean` are repeated in `Slater/Defs.lean`.  The proof is in the library
`Slater`; its last step is `Slater.table` in `Slater/Main.lean`.
-/

@[expose] public section

namespace Slater

/-- The largest Slater index of a tournament with `n` vertices, for `n = 0, 1, …, 15`. -/
theorem largest_slaterIndex (n : Fin 16) :
    IsGreatest {k | ∃ T : Tournament (Fin n), T.slaterIndex = k}
      (![0, 0, 0, 1, 1, 3, 4, 7, 8, 12, 15, 20, 22, 28, 31, 38] n) :=
  table n

end Slater
