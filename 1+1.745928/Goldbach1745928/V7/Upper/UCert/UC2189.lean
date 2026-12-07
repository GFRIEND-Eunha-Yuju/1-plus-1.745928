import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2189 : UTree := .out

theorem chk2189 : UTree.chk ⟨(509336705/3221225472 : ℚ), (21276675/134217728 : ℚ), (19/384 : ℚ), (21276675/134217728 : ℚ), (511943695/3221225472 : ℚ), (19/192 : ℚ)⟩ t2189 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
