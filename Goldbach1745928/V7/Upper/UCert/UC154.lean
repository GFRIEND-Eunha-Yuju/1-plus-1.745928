import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t154 : UTree := .out

theorem chk154 : UTree.chk ⟨(19/192 : ℚ), (396958051/6442450944 : ℚ), (133850003/2147483648 : ℚ), (19/96 : ℚ), (133850003/2147483648 : ℚ), (406142005/6442450944 : ℚ)⟩ t154 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
