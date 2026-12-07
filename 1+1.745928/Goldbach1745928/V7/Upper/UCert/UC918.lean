import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t918 : UTree := .out

theorem chk918 : UTree.chk ⟨(325915493/3221225472 : ℚ), (109829899/1073741824 : ℚ), (19/384 : ℚ), (109829899/1073741824 : ℚ), (333063901/3221225472 : ℚ), (19/192 : ℚ)⟩ t918 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
