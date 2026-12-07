import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t429 : UTree := .out

theorem chk429 : UTree.chk ⟨(19/192 : ℚ), (171516895/2147483648 : ℚ), (525651397/6442450944 : ℚ), (19/96 : ℚ), (525651397/6442450944 : ℚ), (43681/524288 : ℚ)⟩ t429 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
