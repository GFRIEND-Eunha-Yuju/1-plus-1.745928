import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2692 : UTree := .out

theorem chk2692 : UTree.chk ⟨(297503767/1610612736 : ℚ), (596580715/3221225472 : ℚ), (19/384 : ℚ), (596580715/3221225472 : ℚ), (24923079/134217728 : ℚ), (19/192 : ℚ)⟩ t2692 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
