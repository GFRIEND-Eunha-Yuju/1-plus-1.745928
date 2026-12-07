import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t718 : UTree := .out

theorem chk718 : UTree.chk ⟨(19/192 : ℚ), 0, (19/192 : ℚ), (19/96 : ℚ), (19/192 : ℚ), (19/96 : ℚ)⟩ t718 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
