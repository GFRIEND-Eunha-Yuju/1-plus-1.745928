import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t4 : UTree := .out

theorem chk4 : UTree.chk ⟨0, 0, (19/384 : ℚ), (19/384 : ℚ), (19/384 : ℚ), (19/192 : ℚ)⟩ t4 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
