import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t589 : UTree := .out

theorem chk589 : UTree.chk ⟨(19/192 : ℚ), (576129343/6442450944 : ℚ), (577702505/6442450944 : ℚ), (19/96 : ℚ), (577702505/6442450944 : ℚ), (579275705/6442450944 : ℚ)⟩ t589 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
