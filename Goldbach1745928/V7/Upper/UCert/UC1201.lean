import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1201 : UTree := .out

theorem chk1201 : UTree.chk ⟨(50767753/402653184 : ℚ), (204219011/1610612736 : ℚ), (19/384 : ℚ), (204219011/1610612736 : ℚ), (34227835/268435456 : ℚ), (19/192 : ℚ)⟩ t1201 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
