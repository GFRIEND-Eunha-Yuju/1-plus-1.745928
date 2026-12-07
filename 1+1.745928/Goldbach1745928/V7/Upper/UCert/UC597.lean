import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t597 : UTree := .out

theorem chk597 : UTree.chk ⟨(19/192 : ℚ), (579275705/6442450944 : ℚ), (193616289/2147483648 : ℚ), (19/96 : ℚ), (193616289/2147483648 : ℚ), (194140689/2147483648 : ℚ)⟩ t597 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
