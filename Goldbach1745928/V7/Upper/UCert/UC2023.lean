import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2023 : UTree := .out

theorem chk2023 : UTree.chk ⟨(116985223/805306368 : ℚ), (78398313/536870912 : ℚ), (19/384 : ℚ), (78398313/536870912 : ℚ), (157612961/1073741824 : ℚ), (19/192 : ℚ)⟩ t2023 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
