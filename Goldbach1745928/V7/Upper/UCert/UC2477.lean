import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2477 : UTree := .out

theorem chk2477 : UTree.chk ⟨(43681/262144 : ℚ), (542663465/3221225472 : ℚ), (19/384 : ℚ), (542663465/3221225472 : ℚ), (548574821/3221225472 : ℚ), (19/192 : ℚ)⟩ t2477 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
