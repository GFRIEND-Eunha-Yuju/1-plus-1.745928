import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2091 : UTree := .out

theorem chk2091 : UTree.chk ⟨(122120201/805306368 : ℚ), (163261433/1073741824 : ℚ), (19/384 : ℚ), (163261433/1073741824 : ℚ), (245543897/1610612736 : ℚ), (19/192 : ℚ)⟩ t2091 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
