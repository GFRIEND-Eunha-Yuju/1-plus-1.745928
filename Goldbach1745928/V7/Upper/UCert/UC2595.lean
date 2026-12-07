import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2595 : UTree := .out

theorem chk2595 : UTree.chk ⟨(579275705/3221225472 : ℚ), (194140689/1073741824 : ℚ), (19/384 : ℚ), (194140689/1073741824 : ℚ), (9149507/50331648 : ℚ), (19/192 : ℚ)⟩ t2595 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
