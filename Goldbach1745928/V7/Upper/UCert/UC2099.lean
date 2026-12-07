import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2099 : UTree := .out

theorem chk2099 : UTree.chk ⟨(245543897/1610612736 : ℚ), (492391289/3221225472 : ℚ), (19/384 : ℚ), (492391289/3221225472 : ℚ), (2571327/16777216 : ℚ), (19/192 : ℚ)⟩ t2099 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
