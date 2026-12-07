import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t50 : UTree := .out

theorem chk50 : UTree.chk ⟨(43681/524288 : ℚ), (1729/24576 : ℚ), (43681/524288 : ℚ), (19/192 : ℚ), (43681/524288 : ℚ), (19/192 : ℚ)⟩ t50 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
