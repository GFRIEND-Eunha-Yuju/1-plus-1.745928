import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1350 : UTree := .out

theorem chk1350 : UTree.chk ⟨(146194075/1073741824 : ℚ), (441026347/3221225472 : ℚ), (19/384 : ℚ), (441026347/3221225472 : ℚ), (443470469/3221225472 : ℚ), (19/192 : ℚ)⟩ t1350 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
