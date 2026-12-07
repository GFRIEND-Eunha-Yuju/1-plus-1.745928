import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t950 : UTree := .out

theorem chk950 : UTree.chk ⟨(340673477/3221225472 : ℚ), (114191957/1073741824 : ℚ), (19/384 : ℚ), (114191957/1073741824 : ℚ), (344478265/3221225472 : ℚ), (19/192 : ℚ)⟩ t950 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
