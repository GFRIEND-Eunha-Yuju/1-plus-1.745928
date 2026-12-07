import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t557 : UTree := .out

theorem chk557 : UTree.chk ⟨(19/192 : ℚ), (187847965/2147483648 : ℚ), (565117057/6442450944 : ℚ), (19/96 : ℚ), (565117057/6442450944 : ℚ), (566690257/6442450944 : ℚ)⟩ t557 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
