module

public import Slater.Small

/-!
# Both halves regular of index 7 (part A)

`refute 7 32 P Q lo hi`: the first vertex of `P` is beaten by a set of vertices of `Q` whose mask
is one of `lo, …, hi - 1`.
-/

@[expose] public section

namespace Slater

theorem regular_1862522_234629_0 : refute 7 32 1862522 234629 0 82 = true := by decide +kernel
theorem regular_1862522_234629_82 : refute 7 32 1862522 234629 82 128 = true := by decide +kernel
theorem regular_1862522_1160460_0 : refute 7 32 1862522 1160460 0 73 = true := by decide +kernel
theorem regular_1862522_1160460_73 : refute 7 32 1862522 1160460 73 128 = true := by decide +kernel

end Slater
