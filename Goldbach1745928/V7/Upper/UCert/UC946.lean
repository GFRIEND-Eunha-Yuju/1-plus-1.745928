import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t946 : UTree := .out

theorem chk946 : UTree.chk ⟨(333063901/3221225472 : ℚ), (340673477/3221225472 : ℚ), (19/384 : ℚ), (340673477/3221225472 : ℚ), (5441923/50331648 : ℚ), (19/192 : ℚ)⟩ t946 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
