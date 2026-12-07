import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2672 : UTree := .out

theorem chk2672 : UTree.chk ⟨(9149507/50331648 : ℚ), (98119135/536870912 : ℚ), (19/384 : ℚ), (98119135/536870912 : ℚ), (147965293/805306368 : ℚ), (19/192 : ℚ)⟩ t2672 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
