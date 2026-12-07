import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1183 : UTree := .out

theorem chk1183 : UTree.chk ⟨(100387507/805306368 : ℚ), (67307671/536870912 : ℚ), (19/384 : ℚ), (67307671/536870912 : ℚ), (50767753/402653184 : ℚ), (19/192 : ℚ)⟩ t1183 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
