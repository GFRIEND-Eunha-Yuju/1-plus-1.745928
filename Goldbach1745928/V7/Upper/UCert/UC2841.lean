import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2841 : UTree := .out

theorem chk2841 : UTree.chk ⟨(5441923/50331648 : ℚ), (363502243/3221225472 : ℚ), (19/192 : ℚ), (363502243/3221225472 : ℚ), (92701/786432 : ℚ), (5441923/50331648 : ℚ)⟩ t2841 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
