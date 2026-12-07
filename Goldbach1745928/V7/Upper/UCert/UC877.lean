import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t877 : UTree := .out

theorem chk877 : UTree.chk ⟨(610739363/3221225472 : ℚ), (26005699/134217728 : ℚ), (19/768 : ℚ), (26005699/134217728 : ℚ), (19/96 : ℚ), (19/384 : ℚ)⟩ t877 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
