import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2066 : UTree := .out

theorem chk2066 : UTree.chk ⟨(240329917/1610612736 : ℚ), (160654443/1073741824 : ℚ), (19/384 : ℚ), (160654443/1073741824 : ℚ), (60408353/402653184 : ℚ), (19/192 : ℚ)⟩ t2066 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
