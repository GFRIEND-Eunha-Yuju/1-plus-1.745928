import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t906 : UTree := .out

theorem chk906 : UTree.chk ⟨(322341289/3221225472 : ℚ), (108042797/1073741824 : ℚ), (19/384 : ℚ), (108042797/1073741824 : ℚ), (325915493/3221225472 : ℚ), (19/192 : ℚ)⟩ t906 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
