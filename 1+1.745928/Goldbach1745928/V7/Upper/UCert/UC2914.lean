import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2914 : UTree := .out

theorem chk2914 : UTree.chk ⟨(92701/786432 : ℚ), (48541333/402653184 : ℚ), (19/192 : ℚ), (48541333/402653184 : ℚ), (396958051/3221225472 : ℚ), (92701/786432 : ℚ)⟩ t2914 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
