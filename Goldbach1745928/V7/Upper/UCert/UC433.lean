import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t433 : UTree := .out

theorem chk433 : UTree.chk ⟨(19/192 : ℚ), (525651397/6442450944 : ℚ), (528426575/6442450944 : ℚ), (19/96 : ℚ), (528426575/6442450944 : ℚ), (177067251/2147483648 : ℚ)⟩ t433 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
