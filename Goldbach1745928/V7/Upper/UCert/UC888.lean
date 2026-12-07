import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t888 : UTree := .out

theorem chk888 : UTree.chk ⟨(26005699/134217728 : ℚ), (157708873/805306368 : ℚ), (19/768 : ℚ), (157708873/805306368 : ℚ), (19/96 : ℚ), (19/384 : ℚ)⟩ t888 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
