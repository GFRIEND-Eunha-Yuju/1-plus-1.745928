import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2809 : UTree := .out

theorem chk2809 : UTree.chk ⟨(157708873/805306368 : ℚ), (632510171/3221225472 : ℚ), (19/384 : ℚ), (632510171/3221225472 : ℚ), (105697475/536870912 : ℚ), (19/192 : ℚ)⟩ t2809 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
