import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2046 : UTree := .out

theorem chk2046 : UTree.chk ⟨(157612961/1073741824 : ℚ), (237722927/1610612736 : ℚ), (19/384 : ℚ), (237722927/1610612736 : ℚ), (39837737/268435456 : ℚ), (19/192 : ℚ)⟩ t2046 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
