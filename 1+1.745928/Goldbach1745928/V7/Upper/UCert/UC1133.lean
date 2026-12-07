import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1133 : UTree := .out

theorem chk1133 : UTree.chk ⟨(32001415/268435456 : ℚ), (193086911/1610612736 : ℚ), (19/384 : ℚ), (193086911/1610612736 : ℚ), (48541333/402653184 : ℚ), (19/192 : ℚ)⟩ t1133 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
