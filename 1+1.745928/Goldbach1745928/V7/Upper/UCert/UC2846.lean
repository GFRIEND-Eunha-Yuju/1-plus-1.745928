import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2846 : UTree := .out

theorem chk2846 : UTree.chk ⟨(363502243/3221225472 : ℚ), (46450345/402653184 : ℚ), (19/192 : ℚ), (46450345/402653184 : ℚ), (92701/786432 : ℚ), (5441923/50331648 : ℚ)⟩ t2846 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
