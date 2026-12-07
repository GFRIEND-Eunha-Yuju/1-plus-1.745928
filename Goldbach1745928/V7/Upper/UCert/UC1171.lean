import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1171 : UTree := .out

theorem chk1171 : UTree.chk ⟨(199627015/1610612736 : ℚ), (133467343/1073741824 : ℚ), (19/384 : ℚ), (133467343/1073741824 : ℚ), (100387507/805306368 : ℚ), (19/192 : ℚ)⟩ t1171 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
