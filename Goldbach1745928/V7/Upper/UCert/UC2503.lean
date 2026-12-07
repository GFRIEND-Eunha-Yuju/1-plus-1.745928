import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2503 : UTree := .out

theorem chk2503 : UTree.chk ⟨(548574821/3221225472 : ℚ), (551530499/3221225472 : ℚ), (19/384 : ℚ), (551530499/3221225472 : ℚ), (554486177/3221225472 : ℚ), (19/192 : ℚ)⟩ t2503 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
