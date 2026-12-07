import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2668 : UTree := .out

theorem chk2668 : UTree.chk ⟨(9149507/50331648 : ℚ), (587141629/3221225472 : ℚ), (19/384 : ℚ), (587141629/3221225472 : ℚ), (98119135/536870912 : ℚ), (19/192 : ℚ)⟩ t2668 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
