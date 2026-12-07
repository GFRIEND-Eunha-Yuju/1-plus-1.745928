import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2777 : UTree := .out

theorem chk2777 : UTree.chk ⟨(310393709/1610612736 : ℚ), (622462097/3221225472 : ℚ), (19/384 : ℚ), (622462097/3221225472 : ℚ), (26005699/134217728 : ℚ), (19/192 : ℚ)⟩ t2777 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
