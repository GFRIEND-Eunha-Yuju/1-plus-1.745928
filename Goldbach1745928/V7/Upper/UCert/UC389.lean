import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t389 : UTree := .out

theorem chk389 : UTree.chk ⟨(19/192 : ℚ), (249454363/3221225472 : ℚ), (125378929/1610612736 : ℚ), (19/96 : ℚ), (125378929/1610612736 : ℚ), (84020451/1073741824 : ℚ)⟩ t389 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
