import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2015 : UTree := .out

theorem chk2015 : UTree.chk ⟨(19293455/134217728 : ℚ), (116985223/805306368 : ℚ), (19/384 : ℚ), (116985223/805306368 : ℚ), (157612961/1073741824 : ℚ), (19/192 : ℚ)⟩ t2015 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
