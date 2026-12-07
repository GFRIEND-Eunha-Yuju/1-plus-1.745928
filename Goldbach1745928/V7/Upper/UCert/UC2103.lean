import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2103 : UTree := .out

theorem chk2103 : UTree.chk ⟨(1729/12288 : ℚ), (2571327/16777216 : ℚ), (19/384 : ℚ), (2571327/16777216 : ℚ), (43681/262144 : ℚ), (19/192 : ℚ)⟩ t2103 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
