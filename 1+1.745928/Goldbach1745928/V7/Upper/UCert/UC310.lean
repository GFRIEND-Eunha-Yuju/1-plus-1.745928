import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t310 : UTree := .out

theorem chk310 : UTree.chk ⟨(19/192 : ℚ), (114536237/1610612736 : ℚ), (230296967/3221225472 : ℚ), (19/96 : ℚ), (230296967/3221225472 : ℚ), (19293455/268435456 : ℚ)⟩ t310 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
