import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1221 : UTree := .out

theorem chk1221 : UTree.chk ⟨(206515009/1610612736 : ℚ), (138059339/1073741824 : ℚ), (19/384 : ℚ), (138059339/1073741824 : ℚ), (6489469/50331648 : ℚ), (19/192 : ℚ)⟩ t1221 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
