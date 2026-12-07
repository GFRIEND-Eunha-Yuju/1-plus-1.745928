import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2773 : UTree := .out

theorem chk2773 : UTree.chk ⟨(154359515/805306368 : ℚ), (310393709/1610612736 : ℚ), (19/384 : ℚ), (310393709/1610612736 : ℚ), (26005699/134217728 : ℚ), (19/192 : ℚ)⟩ t2773 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
