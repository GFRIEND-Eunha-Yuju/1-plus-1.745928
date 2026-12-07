import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2684 : UTree := .out

theorem chk2684 : UTree.chk ⟨(147965293/805306368 : ℚ), (197811451/1073741824 : ℚ), (19/384 : ℚ), (197811451/1073741824 : ℚ), (297503767/1610612736 : ℚ), (19/192 : ℚ)⟩ t2684 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
