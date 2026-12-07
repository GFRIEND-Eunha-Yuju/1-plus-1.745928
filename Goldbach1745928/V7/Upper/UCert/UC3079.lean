import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t3079 : UTree := .out

theorem chk3079 : UTree.chk ⟨(1729/12288 : ℚ), (19/192 : ℚ), (92701/786432 : ℚ), (19/96 : ℚ), (92701/786432 : ℚ), (1729/12288 : ℚ)⟩ t3079 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
