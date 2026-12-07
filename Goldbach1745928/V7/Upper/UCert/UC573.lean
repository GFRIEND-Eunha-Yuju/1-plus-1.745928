import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t573 : UTree := .out

theorem chk573 : UTree.chk ⟨(19/192 : ℚ), (569836619/6442450944 : ℚ), (190469927/2147483648 : ℚ), (19/96 : ℚ), (190469927/2147483648 : ℚ), (190994327/2147483648 : ℚ)⟩ t573 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
