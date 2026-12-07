import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2221 : UTree := .out

theorem chk2221 : UTree.chk ⟨(517325863/3221225472 : ℚ), (43226121/268435456 : ℚ), (19/384 : ℚ), (43226121/268435456 : ℚ), (520101041/3221225472 : ℚ), (19/192 : ℚ)⟩ t2221 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
