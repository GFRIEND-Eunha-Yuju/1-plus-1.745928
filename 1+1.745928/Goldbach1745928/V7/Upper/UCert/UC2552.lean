import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2552 : UTree := .out

theorem chk2552 : UTree.chk ⟨(560397533/3221225472 : ℚ), (566690257/3221225472 : ℚ), (19/384 : ℚ), (566690257/3221225472 : ℚ), (190994327/1073741824 : ℚ), (19/192 : ℚ)⟩ t2552 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
