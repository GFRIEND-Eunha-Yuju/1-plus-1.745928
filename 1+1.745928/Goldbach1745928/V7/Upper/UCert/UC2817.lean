import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2817 : UTree := .out

theorem chk2817 : UTree.chk ⟨(105697475/536870912 : ℚ), (635859529/3221225472 : ℚ), (19/384 : ℚ), (635859529/3221225472 : ℚ), (19/96 : ℚ), (19/192 : ℚ)⟩ t2817 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
