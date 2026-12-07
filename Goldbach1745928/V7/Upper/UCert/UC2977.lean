import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2977 : UTree := .out

theorem chk2977 : UTree.chk ⟨(1729/12288 : ℚ), (19/192 : ℚ), (320554187/3221225472 : ℚ), (19/96 : ℚ), (320554187/3221225472 : ℚ), (322341289/3221225472 : ℚ)⟩ t2977 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
