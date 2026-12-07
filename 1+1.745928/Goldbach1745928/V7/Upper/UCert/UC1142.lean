import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1142 : UTree := .out

theorem chk1142 : UTree.chk ⟨(48541333/402653184 : ℚ), (65081251/536870912 : ℚ), (19/384 : ℚ), (65081251/536870912 : ℚ), (98161087/805306368 : ℚ), (19/192 : ℚ)⟩ t1142 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
