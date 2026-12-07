import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1287 : UTree := .out

theorem chk1287 : UTree.chk ⟨(6489469/50331648 : ℚ), (424509989/3221225472 : ℚ), (19/384 : ℚ), (424509989/3221225472 : ℚ), (433693981/3221225472 : ℚ), (19/192 : ℚ)⟩ t1287 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
