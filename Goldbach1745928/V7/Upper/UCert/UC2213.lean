import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2213 : UTree := .out

theorem chk2213 : UTree.chk ⟨(171516895/1073741824 : ℚ), (257969137/1610612736 : ℚ), (19/384 : ℚ), (257969137/1610612736 : ℚ), (517325863/3221225472 : ℚ), (19/192 : ℚ)⟩ t2213 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
