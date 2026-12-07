import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t3018 : UTree := .out

theorem chk3018 : UTree.chk ⟨(1729/12288 : ℚ), (333063901/3221225472 : ℚ), (334966295/3221225472 : ℚ), (19/96 : ℚ), (334966295/3221225472 : ℚ), (112289563/1073741824 : ℚ)⟩ t3018 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
