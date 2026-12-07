import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t691 : UTree := .out

theorem chk691 : UTree.chk ⟨(19/192 : ℚ), (610739363/6442450944 : ℚ), (617438041/6442450944 : ℚ), (19/96 : ℚ), (617438041/6442450944 : ℚ), (624136757/6442450944 : ℚ)⟩ t691 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
