module

public import Slater.Small

/-!
# Low half of index 6, other half of index 5 (part 3 of 3)
-/

@[expose] public section

namespace Slater

theorem pairs7_65C : pairsOK 7 32 ((reps 7 6).drop 6) (reps 7 5) = true := by
  decide +kernel

end Slater
