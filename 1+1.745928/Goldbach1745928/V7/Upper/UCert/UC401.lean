import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t401 : UTree := .out

theorem chk401 : UTree.chk ⟨(19/192 : ℚ), (84020451/1073741824 : ℚ), (254668343/3221225472 : ℚ), (19/96 : ℚ), (254668343/3221225472 : ℚ), (171516895/2147483648 : ℚ)⟩ t401 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
