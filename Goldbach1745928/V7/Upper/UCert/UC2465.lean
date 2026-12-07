import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2465 : UTree := .out

theorem chk2465 : UTree.chk ⟨(43681/262144 : ℚ), (134557487/805306368 : ℚ), (19/384 : ℚ), (134557487/805306368 : ℚ), (539707787/3221225472 : ℚ), (19/192 : ℚ)⟩ t2465 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
