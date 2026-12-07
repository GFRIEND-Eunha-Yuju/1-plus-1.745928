import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2515 : UTree := .out

theorem chk2515 : UTree.chk ⟨(554486177/3221225472 : ℚ), (34747751/201326592 : ℚ), (19/384 : ℚ), (34747751/201326592 : ℚ), (557441855/3221225472 : ℚ), (19/192 : ℚ)⟩ t2515 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
