import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2927 : UTree := .out

theorem chk2927 : UTree.chk ⟨(50767753/402653184 : ℚ), (34227835/268435456 : ℚ), (19/192 : ℚ), (34227835/268435456 : ℚ), (6489469/50331648 : ℚ), (92701/786432 : ℚ)⟩ t2927 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
