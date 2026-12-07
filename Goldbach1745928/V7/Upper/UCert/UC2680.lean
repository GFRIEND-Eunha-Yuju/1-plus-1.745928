import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2680 : UTree := .out

theorem chk2680 : UTree.chk ⟨(9149507/50331648 : ℚ), (147965293/805306368 : ℚ), (19/384 : ℚ), (147965293/805306368 : ℚ), (24923079/134217728 : ℚ), (19/192 : ℚ)⟩ t2680 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
