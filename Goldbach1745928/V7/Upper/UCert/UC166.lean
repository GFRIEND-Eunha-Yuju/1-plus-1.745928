import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t166 : UTree := .out

theorem chk166 : UTree.chk ⟨(19/192 : ℚ), (92701/1572864 : ℚ), (6489469/100663296 : ℚ), (19/96 : ℚ), (6489469/100663296 : ℚ), (1729/24576 : ℚ)⟩ t166 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
