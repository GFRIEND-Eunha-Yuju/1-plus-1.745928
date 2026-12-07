import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1379 : UTree := .out

theorem chk1379 : UTree.chk ⟨(448358713/3221225472 : ℚ), (74930129/536870912 : ℚ), (19/384 : ℚ), (74930129/536870912 : ℚ), (450802835/3221225472 : ℚ), (19/192 : ℚ)⟩ t1379 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
