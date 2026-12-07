import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1304 : UTree := .out

theorem chk1304 : UTree.chk ⟨(424509989/3221225472 : ℚ), (143033995/1073741824 : ℚ), (19/384 : ℚ), (143033995/1073741824 : ℚ), (433693981/3221225472 : ℚ), (19/192 : ℚ)⟩ t1304 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
