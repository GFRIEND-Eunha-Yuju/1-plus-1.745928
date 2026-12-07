import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1316 : UTree := .out

theorem chk1316 : UTree.chk ⟨(431397983/3221225472 : ℚ), (72090997/536870912 : ℚ), (19/384 : ℚ), (72090997/536870912 : ℚ), (433693981/3221225472 : ℚ), (19/192 : ℚ)⟩ t1316 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
