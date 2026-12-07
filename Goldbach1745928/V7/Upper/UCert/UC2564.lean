import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2564 : UTree := .out

theorem chk2564 : UTree.chk ⟨(569836619/3221225472 : ℚ), (71426225/402653184 : ℚ), (19/384 : ℚ), (71426225/402653184 : ℚ), (190994327/1073741824 : ℚ), (19/192 : ℚ)⟩ t2564 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
