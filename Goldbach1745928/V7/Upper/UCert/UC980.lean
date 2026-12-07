import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t980 : UTree := .out

theorem chk980 : UTree.chk ⟨(5441923/50331648 : ℚ), (175092733/1610612736 : ℚ), (19/384 : ℚ), (175092733/1610612736 : ℚ), (29340655/268435456 : ℚ), (19/192 : ℚ)⟩ t980 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
