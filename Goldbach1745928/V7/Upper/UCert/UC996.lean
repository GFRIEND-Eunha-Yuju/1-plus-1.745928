import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t996 : UTree := .out

theorem chk996 : UTree.chk ⟨(44486581/402653184 : ℚ), (59632507/536870912 : ℚ), (19/384 : ℚ), (59632507/536870912 : ℚ), (89924359/805306368 : ℚ), (19/192 : ℚ)⟩ t996 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
