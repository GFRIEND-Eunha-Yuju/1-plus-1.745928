import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2726 : UTree := .out

theorem chk2726 : UTree.chk ⟨(101265497/536870912 : ℚ), (609166163/3221225472 : ℚ), (19/384 : ℚ), (609166163/3221225472 : ℚ), (610739363/3221225472 : ℚ), (19/192 : ℚ)⟩ t2726 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
