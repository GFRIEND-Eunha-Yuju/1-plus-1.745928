import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t360 : UTree := .out

theorem chk360 : UTree.chk ⟨(19/192 : ℚ), (488480785/6442450944 : ℚ), (163695925/2147483648 : ℚ), (19/96 : ℚ), (163695925/2147483648 : ℚ), (2571327/33554432 : ℚ)⟩ t360 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
