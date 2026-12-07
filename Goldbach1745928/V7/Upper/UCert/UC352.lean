import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t352 : UTree := .out

theorem chk352 : UTree.chk ⟨(19/192 : ℚ), (161088935/2147483648 : ℚ), (485873795/6442450944 : ℚ), (19/96 : ℚ), (485873795/6442450944 : ℚ), (488480785/6442450944 : ℚ)⟩ t352 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
