import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2583 : UTree := .out

theorem chk2583 : UTree.chk ⟨(576129343/3221225472 : ℚ), (48141877/268435456 : ℚ), (19/384 : ℚ), (48141877/268435456 : ℚ), (579275705/3221225472 : ℚ), (19/192 : ℚ)⟩ t2583 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
