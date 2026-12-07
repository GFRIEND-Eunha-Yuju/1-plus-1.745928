import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2548 : UTree := .out

theorem chk2548 : UTree.chk ⟨(187847965/1073741824 : ℚ), (141279269/805306368 : ℚ), (19/384 : ℚ), (141279269/805306368 : ℚ), (566690257/3221225472 : ℚ), (19/192 : ℚ)⟩ t2548 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
