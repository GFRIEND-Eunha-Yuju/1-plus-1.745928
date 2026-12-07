import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t135 : UTree := .out

theorem chk135 : UTree.chk ⟨(19/192 : ℚ), (19/384 : ℚ), (92701/1572864 : ℚ), (19/96 : ℚ), (92701/1572864 : ℚ), (1729/24576 : ℚ)⟩ t135 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
