import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2197 : UTree := .out

theorem chk2197 : UTree.chk ⟨(511943695/3221225472 : ℚ), (256623595/1610612736 : ℚ), (19/384 : ℚ), (256623595/1610612736 : ℚ), (171516895/1073741824 : ℚ), (19/192 : ℚ)⟩ t2197 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
