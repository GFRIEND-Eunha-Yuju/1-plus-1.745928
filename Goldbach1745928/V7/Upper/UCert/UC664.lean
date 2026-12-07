import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t664 : UTree := .out

theorem chk664 : UTree.chk ⟨(19/192 : ℚ), (24923079/268435456 : ℚ), (151111655/1610612736 : ℚ), (19/96 : ℚ), (151111655/1610612736 : ℚ), (610739363/6442450944 : ℚ)⟩ t664 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
