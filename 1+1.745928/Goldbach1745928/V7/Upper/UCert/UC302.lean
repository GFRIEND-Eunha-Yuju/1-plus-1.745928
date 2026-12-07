import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t302 : UTree := .out

theorem chk302 : UTree.chk ⟨(19/192 : ℚ), (1729/24576 : ℚ), (75949327/1073741824 : ℚ), (19/96 : ℚ), (75949327/1073741824 : ℚ), (114536237/1610612736 : ℚ)⟩ t302 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
