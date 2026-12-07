import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2868 : UTree := .out

theorem chk2868 : UTree.chk ⟨(92701/786432 : ℚ), (19/192 : ℚ), (333063901/3221225472 : ℚ), (1729/12288 : ℚ), (333063901/3221225472 : ℚ), (5441923/50331648 : ℚ)⟩ t2868 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
