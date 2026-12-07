import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1387 : UTree := .out

theorem chk1387 : UTree.chk ⟨(450802835/3221225472 : ℚ), (7062889/50331648 : ℚ), (19/384 : ℚ), (7062889/50331648 : ℚ), (1729/12288 : ℚ), (19/192 : ℚ)⟩ t1387 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
