import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t84 : UTree := .out

theorem chk84 : UTree.chk ⟨0, (19/192 : ℚ), 0, (19/192 : ℚ), (19/96 : ℚ), (19/96 : ℚ)⟩ t84 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
