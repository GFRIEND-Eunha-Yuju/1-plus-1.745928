import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1312 : UTree := .out

theorem chk1312 : UTree.chk ⟨(143033995/1073741824 : ℚ), (431397983/3221225472 : ℚ), (19/384 : ℚ), (431397983/3221225472 : ℚ), (433693981/3221225472 : ℚ), (19/192 : ℚ)⟩ t1312 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
