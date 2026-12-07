import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2493 : UTree := .out

theorem chk2493 : UTree.chk ⟨(43681/262144 : ℚ), (548574821/3221225472 : ℚ), (19/384 : ℚ), (548574821/3221225472 : ℚ), (560397533/3221225472 : ℚ), (19/192 : ℚ)⟩ t2493 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
