import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t581 : UTree := .out

theorem chk581 : UTree.chk ⟨(19/192 : ℚ), (190994327/2147483648 : ℚ), (574556143/6442450944 : ℚ), (19/96 : ℚ), (574556143/6442450944 : ℚ), (576129343/6442450944 : ℚ)⟩ t581 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
