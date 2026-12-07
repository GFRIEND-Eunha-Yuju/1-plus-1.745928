import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t714 : UTree := .out

theorem chk714 : UTree.chk ⟨(19/192 : ℚ), (210278491/2147483648 : ℚ), (634184831/6442450944 : ℚ), (19/96 : ℚ), (634184831/6442450944 : ℚ), (19/192 : ℚ)⟩ t714 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
