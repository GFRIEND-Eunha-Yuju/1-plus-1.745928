import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2254 : UTree := .out

theorem chk2254 : UTree.chk ⟨(528426575/3221225472 : ℚ), (132453541/805306368 : ℚ), (19/384 : ℚ), (132453541/805306368 : ℚ), (177067251/1073741824 : ℚ), (19/192 : ℚ)⟩ t2254 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
