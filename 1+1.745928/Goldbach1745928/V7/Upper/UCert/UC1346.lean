import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1346 : UTree := .out

theorem chk1346 : UTree.chk ⟨(146194075/1073741824 : ℚ), (219902143/1610612736 : ℚ), (19/384 : ℚ), (219902143/1610612736 : ℚ), (441026347/3221225472 : ℚ), (19/192 : ℚ)⟩ t1346 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
