import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1044 : UTree := .out

theorem chk1044 : UTree.chk ⟨(19/192 : ℚ), (92701/786432 : ℚ), (19/384 : ℚ), (92701/786432 : ℚ), (1729/12288 : ℚ), (19/192 : ℚ)⟩ t1044 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
