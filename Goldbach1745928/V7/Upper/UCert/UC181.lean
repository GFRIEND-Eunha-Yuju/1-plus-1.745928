import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t181 : UTree := .out

theorem chk181 : UTree.chk ⟨(19/192 : ℚ), (212254985/3221225472 : ℚ), (214550983/3221225472 : ℚ), (19/96 : ℚ), (214550983/3221225472 : ℚ), (433693981/6442450944 : ℚ)⟩ t181 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
