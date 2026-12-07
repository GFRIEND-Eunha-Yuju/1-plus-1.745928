import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t445 : UTree := .out

theorem chk445 : UTree.chk ⟨(19/192 : ℚ), (1729/24576 : ℚ), (43681/524288 : ℚ), (19/96 : ℚ), (43681/524288 : ℚ), (19/192 : ℚ)⟩ t445 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
