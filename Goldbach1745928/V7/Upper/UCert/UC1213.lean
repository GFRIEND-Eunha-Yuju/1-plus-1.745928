import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1213 : UTree := .out

theorem chk1213 : UTree.chk ⟨(34227835/268435456 : ℚ), (411882019/3221225472 : ℚ), (19/384 : ℚ), (411882019/3221225472 : ℚ), (206515009/1610612736 : ℚ), (19/192 : ℚ)⟩ t1213 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
