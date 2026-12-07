import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1358 : UTree := .out

theorem chk1358 : UTree.chk ⟨(433693981/3221225472 : ℚ), (443470469/3221225472 : ℚ), (19/384 : ℚ), (443470469/3221225472 : ℚ), (1729/12288 : ℚ), (19/192 : ℚ)⟩ t1358 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
