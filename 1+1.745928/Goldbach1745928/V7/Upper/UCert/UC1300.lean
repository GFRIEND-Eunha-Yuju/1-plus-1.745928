import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1300 : UTree := .out

theorem chk1300 : UTree.chk ⟨(426805987/3221225472 : ℚ), (213976993/1610612736 : ℚ), (19/384 : ℚ), (213976993/1610612736 : ℚ), (143033995/1073741824 : ℚ), (19/192 : ℚ)⟩ t1300 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
