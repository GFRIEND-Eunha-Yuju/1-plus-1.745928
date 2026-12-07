import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t3026 : UTree := .out

theorem chk3026 : UTree.chk ⟨(1729/12288 : ℚ), (333063901/3221225472 : ℚ), (340673477/3221225472 : ℚ), (19/96 : ℚ), (340673477/3221225472 : ℚ), (5441923/50331648 : ℚ)⟩ t3026 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
