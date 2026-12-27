module

public import Slater.Small

/-!
# Both halves regular of index 7 (part D)

`refute 7 32 P Q lo hi`: the first vertex of `P` is beaten by a set of vertices of `Q` whose mask
is one of `lo, …, hi - 1`.
-/

@[expose] public section

namespace Slater

theorem regular_936691_1160460_50 : refute 7 32 936691 1160460 50 73 = true := by decide +kernel
theorem regular_936691_1160460_73 : refute 7 32 936691 1160460 73 88 = true := by decide +kernel
theorem regular_936691_1160460_88 : refute 7 32 936691 1160460 88 128 = true := by decide +kernel

end Slater
