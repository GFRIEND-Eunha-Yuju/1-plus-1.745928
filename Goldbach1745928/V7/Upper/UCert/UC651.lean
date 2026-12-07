import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t651 : UTree := .out

theorem chk651 : UTree.chk ⟨(19/192 : ℚ), (147965293/1610612736 : ℚ), (297503767/3221225472 : ℚ), (19/96 : ℚ), (297503767/3221225472 : ℚ), (24923079/268435456 : ℚ)⟩ t651 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
