module

public import Slater.Small

/-!
# Both halves regular of index 7 (part C)

`refute 7 32 P Q lo hi`: the first vertex of `P` is beaten by a set of vertices of `Q` whose mask
is one of `lo, …, hi - 1`.
-/

@[expose] public section

namespace Slater

theorem regular_936691_1160460_0 : refute 7 32 936691 1160460 0 22 = true := by decide +kernel
theorem regular_936691_1160460_22 : refute 7 32 936691 1160460 22 38 = true := by decide +kernel
theorem regular_936691_1160460_38 : refute 7 32 936691 1160460 38 50 = true := by decide +kernel

end Slater
