import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1354 : UTree := .out

theorem chk1354 : UTree.chk ⟨(441026347/3221225472 : ℚ), (18427017/134217728 : ℚ), (19/384 : ℚ), (18427017/134217728 : ℚ), (443470469/3221225472 : ℚ), (19/192 : ℚ)⟩ t1354 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
