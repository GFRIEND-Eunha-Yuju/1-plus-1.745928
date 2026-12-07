import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t3126 : UTree := .out

theorem chk3126 : UTree.chk ⟨(1729/12288 : ℚ), (19293455/134217728 : ℚ), (19/192 : ℚ), (19293455/134217728 : ℚ), (157612961/1073741824 : ℚ), (1729/12288 : ℚ)⟩ t3126 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
