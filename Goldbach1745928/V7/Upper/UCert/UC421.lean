import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t421 : UTree := .out

theorem chk421 : UTree.chk ⟨(19/192 : ℚ), (171516895/2147483648 : ℚ), (520101041/6442450944 : ℚ), (19/96 : ℚ), (520101041/6442450944 : ℚ), (525651397/6442450944 : ℚ)⟩ t421 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
