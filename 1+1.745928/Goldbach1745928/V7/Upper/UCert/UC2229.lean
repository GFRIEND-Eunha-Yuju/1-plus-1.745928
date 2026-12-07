import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2229 : UTree := .out

theorem chk2229 : UTree.chk ⟨(520101041/3221225472 : ℚ), (260744315/1610612736 : ℚ), (19/384 : ℚ), (260744315/1610612736 : ℚ), (174292073/1073741824 : ℚ), (19/192 : ℚ)⟩ t2229 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
