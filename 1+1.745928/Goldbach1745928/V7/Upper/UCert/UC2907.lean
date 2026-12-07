import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2907 : UTree := .out

theorem chk2907 : UTree.chk ⟨(92701/786432 : ℚ), (363502243/3221225472 : ℚ), (46450345/402653184 : ℚ), (1729/12288 : ℚ), (46450345/402653184 : ℚ), (92701/786432 : ℚ)⟩ t2907 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
