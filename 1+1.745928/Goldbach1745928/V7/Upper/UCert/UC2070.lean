import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2070 : UTree := .out

theorem chk2070 : UTree.chk ⟨(157612961/1073741824 : ℚ), (60408353/402653184 : ℚ), (19/384 : ℚ), (60408353/402653184 : ℚ), (2571327/16777216 : ℚ), (19/192 : ℚ)⟩ t2070 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
