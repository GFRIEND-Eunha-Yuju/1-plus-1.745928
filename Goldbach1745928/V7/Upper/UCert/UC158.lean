import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t158 : UTree := .out

theorem chk158 : UTree.chk ⟨(19/192 : ℚ), (396958051/6442450944 : ℚ), (406142005/6442450944 : ℚ), (19/96 : ℚ), (406142005/6442450944 : ℚ), (6489469/100663296 : ℚ)⟩ t158 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
