import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t397 : UTree := .out

theorem chk397 : UTree.chk ⟨(19/192 : ℚ), (84020451/1073741824 : ℚ), (15835303/201326592 : ℚ), (19/96 : ℚ), (15835303/201326592 : ℚ), (254668343/3221225472 : ℚ)⟩ t397 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
