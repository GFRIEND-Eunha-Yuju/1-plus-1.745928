import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2266 : UTree := .out

theorem chk2266 : UTree.chk ⟨(177067251/1073741824 : ℚ), (533976931/3221225472 : ℚ), (19/384 : ℚ), (533976931/3221225472 : ℚ), (43681/262144 : ℚ), (19/192 : ℚ)⟩ t2266 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
