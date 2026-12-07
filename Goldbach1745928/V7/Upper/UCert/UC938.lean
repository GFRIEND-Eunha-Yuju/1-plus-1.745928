import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t938 : UTree := .out

theorem chk938 : UTree.chk ⟨(333063901/3221225472 : ℚ), (112289563/1073741824 : ℚ), (19/384 : ℚ), (112289563/1073741824 : ℚ), (340673477/3221225472 : ℚ), (19/192 : ℚ)⟩ t938 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
