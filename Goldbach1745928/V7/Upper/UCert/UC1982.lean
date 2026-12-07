import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1982 : UTree := .out

theorem chk1982 : UTree.chk ⟨(1729/12288 : ℚ), (114536237/805306368 : ℚ), (19/384 : ℚ), (114536237/805306368 : ℚ), (19293455/134217728 : ℚ), (19/192 : ℚ)⟩ t1982 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
