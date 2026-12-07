import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t898 : UTree := .out

theorem chk898 : UTree.chk ⟨(19/192 : ℚ), (320554187/3221225472 : ℚ), (19/384 : ℚ), (320554187/3221225472 : ℚ), (322341289/3221225472 : ℚ), (19/192 : ℚ)⟩ t898 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
