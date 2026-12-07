import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t512 : UTree := .out

theorem chk512 : UTree.chk ⟨(19/192 : ℚ), (43681/524288 : ℚ), (67463471/805306368 : ℚ), (19/96 : ℚ), (67463471/805306368 : ℚ), (271331723/3221225472 : ℚ)⟩ t512 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
