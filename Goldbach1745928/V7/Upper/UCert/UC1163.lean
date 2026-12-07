import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1163 : UTree := .out

theorem chk1163 : UTree.chk ⟨(396958051/3221225472 : ℚ), (398106031/3221225472 : ℚ), (19/384 : ℚ), (398106031/3221225472 : ℚ), (199627015/1610612736 : ℚ), (19/192 : ℚ)⟩ t1163 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
