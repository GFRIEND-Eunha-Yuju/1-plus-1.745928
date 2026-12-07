import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1197 : UTree := .out

theorem chk1197 : UTree.chk ⟨(50767753/402653184 : ℚ), (135763341/1073741824 : ℚ), (19/384 : ℚ), (135763341/1073741824 : ℚ), (204219011/1610612736 : ℚ), (19/192 : ℚ)⟩ t1197 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
