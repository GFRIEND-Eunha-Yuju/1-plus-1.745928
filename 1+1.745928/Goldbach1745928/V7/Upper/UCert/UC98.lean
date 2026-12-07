import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t98 : UTree := .out

theorem chk98 : UTree.chk ⟨(19/192 : ℚ), 0, (19/384 : ℚ), (19/96 : ℚ), (19/384 : ℚ), (19/192 : ℚ)⟩ t98 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
