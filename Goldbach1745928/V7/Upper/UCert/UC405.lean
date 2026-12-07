import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t405 : UTree := .out

theorem chk405 : UTree.chk ⟨(19/192 : ℚ), (254668343/3221225472 : ℚ), (42661973/536870912 : ℚ), (19/96 : ℚ), (42661973/536870912 : ℚ), (171516895/2147483648 : ℚ)⟩ t405 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
