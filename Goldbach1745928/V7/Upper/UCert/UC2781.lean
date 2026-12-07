import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2781 : UTree := .out

theorem chk2781 : UTree.chk ⟨(610739363/3221225472 : ℚ), (26005699/134217728 : ℚ), (19/384 : ℚ), (26005699/134217728 : ℚ), (19/96 : ℚ), (19/192 : ℚ)⟩ t2781 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
