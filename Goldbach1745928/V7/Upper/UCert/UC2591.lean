import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2591 : UTree := .out

theorem chk2591 : UTree.chk ⟨(579275705/3221225472 : ℚ), (290424443/1610612736 : ℚ), (19/384 : ℚ), (290424443/1610612736 : ℚ), (194140689/1073741824 : ℚ), (19/192 : ℚ)⟩ t2591 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
