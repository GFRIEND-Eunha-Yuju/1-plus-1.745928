import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t326 : UTree := .out

theorem chk326 : UTree.chk ⟨(19/192 : ℚ), (116985223/1610612736 : ℚ), (78398313/1073741824 : ℚ), (19/96 : ℚ), (78398313/1073741824 : ℚ), (157612961/2147483648 : ℚ)⟩ t326 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
