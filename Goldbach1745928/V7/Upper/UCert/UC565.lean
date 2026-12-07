import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t565 : UTree := .out

theorem chk565 : UTree.chk ⟨(19/192 : ℚ), (566690257/6442450944 : ℚ), (568263419/6442450944 : ℚ), (19/96 : ℚ), (568263419/6442450944 : ℚ), (569836619/6442450944 : ℚ)⟩ t565 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
