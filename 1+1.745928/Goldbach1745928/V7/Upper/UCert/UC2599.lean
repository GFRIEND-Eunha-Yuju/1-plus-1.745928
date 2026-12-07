import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2599 : UTree := .out

theorem chk2599 : UTree.chk ⟨(194140689/1073741824 : ℚ), (36499703/201326592 : ℚ), (19/384 : ℚ), (36499703/201326592 : ℚ), (9149507/50331648 : ℚ), (19/192 : ℚ)⟩ t2599 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
