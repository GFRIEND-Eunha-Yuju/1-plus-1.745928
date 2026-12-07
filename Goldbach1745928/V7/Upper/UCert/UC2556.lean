import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2556 : UTree := .out

theorem chk2556 : UTree.chk ⟨(566690257/3221225472 : ℚ), (94710573/536870912 : ℚ), (19/384 : ℚ), (94710573/536870912 : ℚ), (569836619/3221225472 : ℚ), (19/192 : ℚ)⟩ t2556 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
