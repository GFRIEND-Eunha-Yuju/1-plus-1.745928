import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2523 : UTree := .out

theorem chk2523 : UTree.chk ⟨(557441855/3221225472 : ℚ), (279459847/1610612736 : ℚ), (19/384 : ℚ), (279459847/1610612736 : ℚ), (560397533/3221225472 : ℚ), (19/192 : ℚ)⟩ t2523 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
