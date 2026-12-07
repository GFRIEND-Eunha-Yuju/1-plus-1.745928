import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1150 : UTree := .out

theorem chk1150 : UTree.chk ⟨(98161087/805306368 : ℚ), (197400595/1610612736 : ℚ), (19/384 : ℚ), (197400595/1610612736 : ℚ), (396958051/3221225472 : ℚ), (19/192 : ℚ)⟩ t1150 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
