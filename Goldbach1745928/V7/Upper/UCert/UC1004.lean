import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1004 : UTree := .out

theorem chk1004 : UTree.chk ⟨(89924359/805306368 : ℚ), (180799915/1610612736 : ℚ), (19/384 : ℚ), (180799915/1610612736 : ℚ), (363502243/3221225472 : ℚ), (19/192 : ℚ)⟩ t1004 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
