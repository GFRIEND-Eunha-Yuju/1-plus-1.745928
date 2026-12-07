import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1000 : UTree := .out

theorem chk1000 : UTree.chk ⟨(44486581/402653184 : ℚ), (89924359/805306368 : ℚ), (19/384 : ℚ), (89924359/805306368 : ℚ), (363502243/3221225472 : ℚ), (19/192 : ℚ)⟩ t1000 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
