module

public import Slater.Small

/-!
# Both halves regular of index 7 (part B)

`refute 7 32 P Q lo hi`: the first vertex of `P` is beaten by a set of vertices of `Q` whose mask
is one of `lo, …, hi - 1`.
-/

@[expose] public section

namespace Slater

theorem regular_936691_234629_0 : refute 7 32 936691 234629 0 35 = true := by decide +kernel
theorem regular_936691_234629_35 : refute 7 32 936691 234629 35 52 = true := by decide +kernel
theorem regular_936691_234629_52 : refute 7 32 936691 234629 52 82 = true := by decide +kernel
theorem regular_936691_234629_82 : refute 7 32 936691 234629 82 128 = true := by decide +kernel

end Slater
