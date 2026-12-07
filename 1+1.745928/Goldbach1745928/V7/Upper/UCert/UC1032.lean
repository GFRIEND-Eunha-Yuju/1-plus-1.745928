import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1032 : UTree := .out

theorem chk1032 : UTree.chk ⟨(46450345/402653184 : ℚ), (186813947/1610612736 : ℚ), (19/384 : ℚ), (186813947/1610612736 : ℚ), (31304419/268435456 : ℚ), (19/192 : ℚ)⟩ t1032 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
