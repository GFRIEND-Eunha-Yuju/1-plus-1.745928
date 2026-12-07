import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t865 : UTree := .out

theorem chk865 : UTree.chk ⟨(610739363/3221225472 : ℚ), (102348117/536870912 : ℚ), (19/768 : ℚ), (102348117/536870912 : ℚ), (154359515/805306368 : ℚ), (19/384 : ℚ)⟩ t865 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
