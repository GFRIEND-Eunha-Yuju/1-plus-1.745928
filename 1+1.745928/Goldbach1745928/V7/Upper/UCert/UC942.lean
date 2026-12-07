import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t942 : UTree := .out

theorem chk942 : UTree.chk ⟨(112289563/1073741824 : ℚ), (338771083/3221225472 : ℚ), (19/384 : ℚ), (338771083/3221225472 : ℚ), (340673477/3221225472 : ℚ), (19/192 : ℚ)⟩ t942 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
