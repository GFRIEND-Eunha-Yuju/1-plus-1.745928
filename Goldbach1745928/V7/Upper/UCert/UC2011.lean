import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2011 : UTree := .out

theorem chk2011 : UTree.chk ⟨(232745953/1610612736 : ℚ), (155572133/1073741824 : ℚ), (19/384 : ℚ), (155572133/1073741824 : ℚ), (116985223/805306368 : ℚ), (19/192 : ℚ)⟩ t2011 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
