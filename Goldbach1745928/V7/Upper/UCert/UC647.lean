import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t647 : UTree := .out

theorem chk647 : UTree.chk ⟨(19/192 : ℚ), (9149507/100663296 : ℚ), (147965293/1610612736 : ℚ), (19/96 : ℚ), (147965293/1610612736 : ℚ), (24923079/268435456 : ℚ)⟩ t647 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
