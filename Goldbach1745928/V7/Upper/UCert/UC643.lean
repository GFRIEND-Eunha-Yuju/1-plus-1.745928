import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t643 : UTree := .out

theorem chk643 : UTree.chk ⟨(19/192 : ℚ), (98119135/1073741824 : ℚ), (147571993/1610612736 : ℚ), (19/96 : ℚ), (147571993/1610612736 : ℚ), (147965293/1610612736 : ℚ)⟩ t643 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
