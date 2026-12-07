import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t28 : UTree := .out

theorem chk28 : UTree.chk ⟨(1729/24576 : ℚ), (2571327/33554432 : ℚ), (19/384 : ℚ), (2571327/33554432 : ℚ), (43681/524288 : ℚ), (1729/24576 : ℚ)⟩ t28 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
