import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t202 : UTree := .out

theorem chk202 : UTree.chk ⟨(19/192 : ℚ), (19/384 : ℚ), (1729/24576 : ℚ), (19/96 : ℚ), (1729/24576 : ℚ), (19/192 : ℚ)⟩ t202 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
