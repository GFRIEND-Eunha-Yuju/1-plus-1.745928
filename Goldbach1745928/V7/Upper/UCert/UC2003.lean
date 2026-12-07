import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2003 : UTree := .out

theorem chk2003 : UTree.chk ⟨(19293455/134217728 : ℚ), (464267413/3221225472 : ℚ), (19/384 : ℚ), (464267413/3221225472 : ℚ), (232745953/1610612736 : ℚ), (19/192 : ℚ)⟩ t2003 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
