import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1994 : UTree := .out

theorem chk1994 : UTree.chk ⟨(230296967/1610612736 : ℚ), (461818427/3221225472 : ℚ), (19/384 : ℚ), (461818427/3221225472 : ℚ), (19293455/134217728 : ℚ), (19/192 : ℚ)⟩ t1994 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
