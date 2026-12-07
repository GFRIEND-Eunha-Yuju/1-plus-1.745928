import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2262 : UTree := .out

theorem chk2262 : UTree.chk ⟨(177067251/1073741824 : ℚ), (266294671/1610612736 : ℚ), (19/384 : ℚ), (266294671/1610612736 : ℚ), (533976931/3221225472 : ℚ), (19/192 : ℚ)⟩ t2262 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
