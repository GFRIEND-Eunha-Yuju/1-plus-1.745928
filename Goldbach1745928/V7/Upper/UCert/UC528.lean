import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t528 : UTree := .out

theorem chk528 : UTree.chk ⟨(19/192 : ℚ), (274287401/3221225472 : ℚ), (34470655/402653184 : ℚ), (19/96 : ℚ), (34470655/402653184 : ℚ), (277243079/3221225472 : ℚ)⟩ t528 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
