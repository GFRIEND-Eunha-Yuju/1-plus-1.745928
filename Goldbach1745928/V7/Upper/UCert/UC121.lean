import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t121 : UTree := .out

theorem chk121 : UTree.chk ⟨(19/192 : ℚ), (19/384 : ℚ), (5441923/100663296 : ℚ), (19/96 : ℚ), (5441923/100663296 : ℚ), (92701/1572864 : ℚ)⟩ t121 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
