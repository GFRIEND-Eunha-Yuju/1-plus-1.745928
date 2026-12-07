import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t336 : UTree := .out

theorem chk336 : UTree.chk ⟨(19/192 : ℚ), (157612961/2147483648 : ℚ), (158481945/2147483648 : ℚ), (19/96 : ℚ), (158481945/2147483648 : ℚ), (478052825/6442450944 : ℚ)⟩ t336 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
