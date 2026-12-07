import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2587 : UTree := .out

theorem chk2587 : UTree.chk ⟨(190994327/1073741824 : ℚ), (579275705/3221225472 : ℚ), (19/384 : ℚ), (579275705/3221225472 : ℚ), (9149507/50331648 : ℚ), (19/192 : ℚ)⟩ t2587 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
