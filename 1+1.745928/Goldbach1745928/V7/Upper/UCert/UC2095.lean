import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2095 : UTree := .out

theorem chk2095 : UTree.chk ⟨(122120201/805306368 : ℚ), (245543897/1610612736 : ℚ), (19/384 : ℚ), (245543897/1610612736 : ℚ), (2571327/16777216 : ℚ), (19/192 : ℚ)⟩ t2095 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
