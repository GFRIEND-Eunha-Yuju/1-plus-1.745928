import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2964 : UTree := .out

theorem chk2964 : UTree.chk ⟨(433693981/3221225472 : ℚ), (443470469/3221225472 : ℚ), (19/192 : ℚ), (443470469/3221225472 : ℚ), (1729/12288 : ℚ), (92701/786432 : ℚ)⟩ t2964 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
