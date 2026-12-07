import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2676 : UTree := .out

theorem chk2676 : UTree.chk ⟨(98119135/536870912 : ℚ), (590287991/3221225472 : ℚ), (19/384 : ℚ), (590287991/3221225472 : ℚ), (147965293/805306368 : ℚ), (19/192 : ℚ)⟩ t2676 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
