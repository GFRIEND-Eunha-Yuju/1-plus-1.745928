import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t322 : UTree := .out

theorem chk322 : UTree.chk ⟨(19/192 : ℚ), (19293455/268435456 : ℚ), (116985223/1610612736 : ℚ), (19/96 : ℚ), (116985223/1610612736 : ℚ), (157612961/2147483648 : ℚ)⟩ t322 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
