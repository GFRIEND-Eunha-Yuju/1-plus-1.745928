import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2181 : UTree := .out

theorem chk2181 : UTree.chk ⟨(168909905/1073741824 : ℚ), (254016605/1610612736 : ℚ), (19/384 : ℚ), (254016605/1610612736 : ℚ), (509336705/3221225472 : ℚ), (19/192 : ℚ)⟩ t2181 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
