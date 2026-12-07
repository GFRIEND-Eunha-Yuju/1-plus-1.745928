import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2960 : UTree := .out

theorem chk2960 : UTree.chk ⟨(433693981/3221225472 : ℚ), (146194075/1073741824 : ℚ), (19/192 : ℚ), (146194075/1073741824 : ℚ), (443470469/3221225472 : ℚ), (92701/786432 : ℚ)⟩ t2960 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
