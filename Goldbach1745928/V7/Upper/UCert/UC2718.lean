import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2718 : UTree := .out

theorem chk2718 : UTree.chk ⟨(151111655/805306368 : ℚ), (606019801/3221225472 : ℚ), (19/384 : ℚ), (606019801/3221225472 : ℚ), (101265497/536870912 : ℚ), (19/192 : ℚ)⟩ t2718 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
