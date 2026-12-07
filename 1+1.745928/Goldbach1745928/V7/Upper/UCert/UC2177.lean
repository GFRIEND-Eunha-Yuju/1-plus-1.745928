import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2177 : UTree := .out

theorem chk2177 : UTree.chk ⟨(504122725/3221225472 : ℚ), (168909905/1073741824 : ℚ), (19/384 : ℚ), (168909905/1073741824 : ℚ), (509336705/3221225472 : ℚ), (19/192 : ℚ)⟩ t2177 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
