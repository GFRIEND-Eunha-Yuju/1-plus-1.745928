import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1179 : UTree := .out

theorem chk1179 : UTree.chk ⟨(100387507/805306368 : ℚ), (402698027/3221225472 : ℚ), (19/384 : ℚ), (402698027/3221225472 : ℚ), (67307671/536870912 : ℚ), (19/192 : ℚ)⟩ t1179 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
