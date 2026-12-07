import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t540 : UTree := .out

theorem chk540 : UTree.chk ⟨(19/192 : ℚ), (43681/524288 : ℚ), (560397533/6442450944 : ℚ), (19/96 : ℚ), (560397533/6442450944 : ℚ), (9149507/100663296 : ℚ)⟩ t540 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
