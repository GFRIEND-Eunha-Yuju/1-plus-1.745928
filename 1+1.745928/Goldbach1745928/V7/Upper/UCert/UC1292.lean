import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1292 : UTree := .out

theorem chk1292 : UTree.chk ⟨(424509989/3221225472 : ℚ), (35471499/268435456 : ℚ), (19/384 : ℚ), (35471499/268435456 : ℚ), (426805987/3221225472 : ℚ), (19/192 : ℚ)⟩ t1292 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
