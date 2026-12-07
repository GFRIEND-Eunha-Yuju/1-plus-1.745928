import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1338 : UTree := .out

theorem chk1338 : UTree.chk ⟨(436138103/3221225472 : ℚ), (109340041/805306368 : ℚ), (19/384 : ℚ), (109340041/805306368 : ℚ), (146194075/1073741824 : ℚ), (19/192 : ℚ)⟩ t1338 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
