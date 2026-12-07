import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1129 : UTree := .out

theorem chk1129 : UTree.chk ⟨(92701/786432 : ℚ), (32001415/268435456 : ℚ), (19/384 : ℚ), (32001415/268435456 : ℚ), (48541333/402653184 : ℚ), (19/192 : ℚ)⟩ t1129 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
