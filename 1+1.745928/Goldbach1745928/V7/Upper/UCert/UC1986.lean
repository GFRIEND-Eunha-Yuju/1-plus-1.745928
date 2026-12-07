import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1986 : UTree := .out

theorem chk1986 : UTree.chk ⟨(114536237/805306368 : ℚ), (153123147/1073741824 : ℚ), (19/384 : ℚ), (153123147/1073741824 : ℚ), (230296967/1610612736 : ℚ), (19/192 : ℚ)⟩ t1986 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
