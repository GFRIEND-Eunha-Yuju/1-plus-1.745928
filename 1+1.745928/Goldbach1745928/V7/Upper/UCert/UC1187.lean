import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1187 : UTree := .out

theorem chk1187 : UTree.chk ⟨(67307671/536870912 : ℚ), (404994025/3221225472 : ℚ), (19/384 : ℚ), (404994025/3221225472 : ℚ), (50767753/402653184 : ℚ), (19/192 : ℚ)⟩ t1187 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
