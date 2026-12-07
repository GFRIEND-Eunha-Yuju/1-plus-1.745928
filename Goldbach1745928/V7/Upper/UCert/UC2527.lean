import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2527 : UTree := .out

theorem chk2527 : UTree.chk ⟨(43681/262144 : ℚ), (560397533/3221225472 : ℚ), (19/384 : ℚ), (560397533/3221225472 : ℚ), (9149507/50331648 : ℚ), (19/192 : ℚ)⟩ t2527 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
