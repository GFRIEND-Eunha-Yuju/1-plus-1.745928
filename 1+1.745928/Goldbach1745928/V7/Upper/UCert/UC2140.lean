import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2140 : UTree := .out

theorem chk2140 : UTree.chk ⟨(2571327/16777216 : ℚ), (41249855/268435456 : ℚ), (19/384 : ℚ), (41249855/268435456 : ℚ), (496301755/3221225472 : ℚ), (19/192 : ℚ)⟩ t2140 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
