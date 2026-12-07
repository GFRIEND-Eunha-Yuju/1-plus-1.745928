import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2769 : UTree := .out

theorem chk2769 : UTree.chk ⟨(154359515/805306368 : ℚ), (206370913/1073741824 : ℚ), (19/384 : ℚ), (206370913/1073741824 : ℚ), (310393709/1610612736 : ℚ), (19/192 : ℚ)⟩ t2769 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
