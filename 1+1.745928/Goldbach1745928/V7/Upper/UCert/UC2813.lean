import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2813 : UTree := .out

theorem chk2813 : UTree.chk ⟨(157708873/805306368 : ℚ), (105697475/536870912 : ℚ), (19/384 : ℚ), (105697475/536870912 : ℚ), (19/96 : ℚ), (19/192 : ℚ)⟩ t2813 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
