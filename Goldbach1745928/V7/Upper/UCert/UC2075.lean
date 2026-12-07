import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2075 : UTree := .out

theorem chk2075 : UTree.chk ⟨(60408353/402653184 : ℚ), (484570319/3221225472 : ℚ), (19/384 : ℚ), (484570319/3221225472 : ℚ), (80978969/536870912 : ℚ), (19/192 : ℚ)⟩ t2075 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
