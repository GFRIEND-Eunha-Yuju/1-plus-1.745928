import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t144 : UTree := .out

theorem chk144 : UTree.chk ⟨(19/192 : ℚ), (92701/1572864 : ℚ), (48541333/805306368 : ℚ), (19/96 : ℚ), (48541333/805306368 : ℚ), (396958051/6442450944 : ℚ)⟩ t144 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
