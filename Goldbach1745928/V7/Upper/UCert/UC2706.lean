import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2706 : UTree := .out

theorem chk2706 : UTree.chk ⟨(24923079/134217728 : ℚ), (300650129/1610612736 : ℚ), (19/384 : ℚ), (300650129/1610612736 : ℚ), (151111655/805306368 : ℚ), (19/192 : ℚ)⟩ t2706 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
