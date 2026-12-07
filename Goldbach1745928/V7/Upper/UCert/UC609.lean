import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t609 : UTree := .out

theorem chk609 : UTree.chk ⟨(19/192 : ℚ), (43681/524288 : ℚ), (9149507/100663296 : ℚ), (19/96 : ℚ), (9149507/100663296 : ℚ), (19/192 : ℚ)⟩ t609 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
