import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2797 : UTree := .out

theorem chk2797 : UTree.chk ⟨(26005699/134217728 : ℚ), (313743067/1610612736 : ℚ), (19/384 : ℚ), (313743067/1610612736 : ℚ), (157708873/805306368 : ℚ), (19/192 : ℚ)⟩ t2797 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
