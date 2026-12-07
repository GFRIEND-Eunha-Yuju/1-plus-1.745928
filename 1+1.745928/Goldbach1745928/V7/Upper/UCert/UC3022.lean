import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t3022 : UTree := .out

theorem chk3022 : UTree.chk ⟨(1729/12288 : ℚ), (333063901/3221225472 : ℚ), (112289563/1073741824 : ℚ), (19/96 : ℚ), (112289563/1073741824 : ℚ), (340673477/3221225472 : ℚ)⟩ t3022 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
