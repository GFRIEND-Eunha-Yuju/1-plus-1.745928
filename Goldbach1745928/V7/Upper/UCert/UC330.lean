import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t330 : UTree := .out

theorem chk330 : UTree.chk ⟨(19/192 : ℚ), (1729/24576 : ℚ), (157612961/2147483648 : ℚ), (19/96 : ℚ), (157612961/2147483648 : ℚ), (2571327/33554432 : ℚ)⟩ t330 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
