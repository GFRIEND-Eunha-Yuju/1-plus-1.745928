import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2164 : UTree := .out

theorem chk2164 : UTree.chk ⟨(501515735/3221225472 : ℚ), (83803205/536870912 : ℚ), (19/384 : ℚ), (83803205/536870912 : ℚ), (504122725/3221225472 : ℚ), (19/192 : ℚ)⟩ t2164 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
