import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t695 : UTree := .out

theorem chk695 : UTree.chk ⟨(19/192 : ℚ), (617438041/6442450944 : ℚ), (206929133/2147483648 : ℚ), (19/96 : ℚ), (206929133/2147483648 : ℚ), (624136757/6442450944 : ℚ)⟩ t695 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
