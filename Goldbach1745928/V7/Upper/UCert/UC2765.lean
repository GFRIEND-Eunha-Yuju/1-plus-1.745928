import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2765 : UTree := .out

theorem chk2765 : UTree.chk ⟨(610739363/3221225472 : ℚ), (154359515/805306368 : ℚ), (19/384 : ℚ), (154359515/805306368 : ℚ), (26005699/134217728 : ℚ), (19/192 : ℚ)⟩ t2765 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
