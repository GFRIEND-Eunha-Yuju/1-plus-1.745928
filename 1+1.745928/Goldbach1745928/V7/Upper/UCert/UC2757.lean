import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2757 : UTree := .out

theorem chk2757 : UTree.chk ⟨(610739363/3221225472 : ℚ), (102348117/536870912 : ℚ), (19/384 : ℚ), (102348117/536870912 : ℚ), (154359515/805306368 : ℚ), (19/192 : ℚ)⟩ t2757 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
