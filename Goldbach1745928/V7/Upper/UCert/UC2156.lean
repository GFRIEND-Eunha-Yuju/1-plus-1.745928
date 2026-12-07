import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2156 : UTree := .out

theorem chk2156 : UTree.chk ⟨(166302915/1073741824 : ℚ), (31263265/201326592 : ℚ), (19/384 : ℚ), (31263265/201326592 : ℚ), (501515735/3221225472 : ℚ), (19/192 : ℚ)⟩ t2156 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
