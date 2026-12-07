import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t984 : UTree := .out

theorem chk984 : UTree.chk ⟨(5441923/50331648 : ℚ), (29340655/268435456 : ℚ), (19/384 : ℚ), (29340655/268435456 : ℚ), (44486581/402653184 : ℚ), (19/192 : ℚ)⟩ t984 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
