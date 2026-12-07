import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t902 : UTree := .out

theorem chk902 : UTree.chk ⟨(19/192 : ℚ), (322341289/3221225472 : ℚ), (19/384 : ℚ), (322341289/3221225472 : ℚ), (325915493/3221225472 : ℚ), (19/192 : ℚ)⟩ t902 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
