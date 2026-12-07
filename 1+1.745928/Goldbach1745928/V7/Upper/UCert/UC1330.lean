import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1330 : UTree := .out

theorem chk1330 : UTree.chk ⟨(433693981/3221225472 : ℚ), (72486007/536870912 : ℚ), (19/384 : ℚ), (72486007/536870912 : ℚ), (436138103/3221225472 : ℚ), (19/192 : ℚ)⟩ t1330 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
