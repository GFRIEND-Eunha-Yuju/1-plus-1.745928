import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1028 : UTree := .out

theorem chk1028 : UTree.chk ⟨(363502243/3221225472 : ℚ), (46450345/402653184 : ℚ), (19/384 : ℚ), (46450345/402653184 : ℚ), (92701/786432 : ℚ), (19/192 : ℚ)⟩ t1028 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
