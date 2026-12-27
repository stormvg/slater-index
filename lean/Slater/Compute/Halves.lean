module

public import Slater.Small

/-!
# Pairs of halves, checked by the kernel

`pairsOK q t (reps q a) (reps q a')` says that no tournament on `2 q` vertices whose low half has
index `a` and whose other half has index `a'` needs `t` backward arcs.  Only pairs with
`a + a' + q (q - 1) / 2 ≥ t` have to be considered.
-/

@[expose] public section

namespace Slater

/-- Six vertices, target 5. -/
theorem pairs3_11 : pairsOK 3 5 (reps 3 1) (reps 3 1) = true := by decide +kernel
/-- Ten vertices, target 16. -/
theorem pairs5_33 : pairsOK 5 16 (reps 5 3) (reps 5 3) = true := by decide +kernel
/-- Twelve vertices, target 23. -/
theorem pairs6_44 : pairsOK 6 23 (reps 6 4) (reps 6 4) = true := by decide +kernel
/-! Fourteen vertices, target 32. -/
theorem pairs7_47 : pairsOK 7 32 (reps 7 4) (reps 7 7) = true := by decide +kernel
theorem pairs7_56 : pairsOK 7 32 (reps 7 5) (reps 7 6) = true := by decide +kernel
theorem pairs7_57 : pairsOK 7 32 (reps 7 5) (reps 7 7) = true := by decide +kernel
theorem pairs7_66 : pairsOK 7 32 (reps 7 6) (reps 7 6) = true := by decide +kernel
theorem pairs7_67 : pairsOK 7 32 (reps 7 6) (reps 7 7) = true := by decide +kernel

end Slater
