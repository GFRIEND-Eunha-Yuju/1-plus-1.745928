import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2829 : UTree := .out

theorem chk2829 : UTree.chk ⟨(5441923/50331648 : ℚ), (19/192 : ℚ), (333063901/3221225472 : ℚ), (92701/786432 : ℚ), (333063901/3221225472 : ℚ), (5441923/50331648 : ℚ)⟩ t2829 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
