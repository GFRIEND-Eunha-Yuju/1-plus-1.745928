import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2579 : UTree := .out

theorem chk2579 : UTree.chk ⟨(190994327/1073741824 : ℚ), (576129343/3221225472 : ℚ), (19/384 : ℚ), (576129343/3221225472 : ℚ), (579275705/3221225472 : ℚ), (19/192 : ℚ)⟩ t2579 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
