import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1024 : UTree := .out

theorem chk1024 : UTree.chk ⟨(91888123/805306368 : ℚ), (61596271/536870912 : ℚ), (19/384 : ℚ), (61596271/536870912 : ℚ), (46450345/402653184 : ℚ), (19/192 : ℚ)⟩ t1024 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
