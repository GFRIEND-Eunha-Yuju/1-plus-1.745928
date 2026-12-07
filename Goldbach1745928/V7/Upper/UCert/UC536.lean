import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t536 : UTree := .out

theorem chk536 : UTree.chk ⟨(19/192 : ℚ), (277243079/3221225472 : ℚ), (139360459/1610612736 : ℚ), (19/96 : ℚ), (139360459/1610612736 : ℚ), (560397533/6442450944 : ℚ)⟩ t536 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
