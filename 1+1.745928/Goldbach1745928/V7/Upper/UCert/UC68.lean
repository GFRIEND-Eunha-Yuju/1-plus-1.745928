import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t68 : UTree := .out

theorem chk68 : UTree.chk ⟨(43681/524288 : ℚ), (43681/524288 : ℚ), (9149507/100663296 : ℚ), (9149507/100663296 : ℚ), (9149507/100663296 : ℚ), (19/192 : ℚ)⟩ t68 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
