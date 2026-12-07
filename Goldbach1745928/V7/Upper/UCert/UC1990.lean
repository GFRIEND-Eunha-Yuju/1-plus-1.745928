import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1990 : UTree := .out

theorem chk1990 : UTree.chk ⟨(114536237/805306368 : ℚ), (230296967/1610612736 : ℚ), (19/384 : ℚ), (230296967/1610612736 : ℚ), (19293455/134217728 : ℚ), (19/192 : ℚ)⟩ t1990 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
