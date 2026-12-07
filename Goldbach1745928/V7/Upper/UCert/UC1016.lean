import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1016 : UTree := .out

theorem chk1016 : UTree.chk ⟨(363502243/3221225472 : ℚ), (182763679/1610612736 : ℚ), (19/384 : ℚ), (182763679/1610612736 : ℚ), (91888123/805306368 : ℚ), (19/192 : ℚ)⟩ t1016 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
