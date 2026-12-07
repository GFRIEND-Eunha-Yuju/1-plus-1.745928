import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2560 : UTree := .out

theorem chk2560 : UTree.chk ⟨(566690257/3221225472 : ℚ), (569836619/3221225472 : ℚ), (19/384 : ℚ), (569836619/3221225472 : ℚ), (190994327/1073741824 : ℚ), (19/192 : ℚ)⟩ t2560 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
