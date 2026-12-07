import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1040 : UTree := .out

theorem chk1040 : UTree.chk ⟨(31304419/268435456 : ℚ), (188839081/1610612736 : ℚ), (19/384 : ℚ), (188839081/1610612736 : ℚ), (92701/786432 : ℚ), (19/192 : ℚ)⟩ t1040 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
