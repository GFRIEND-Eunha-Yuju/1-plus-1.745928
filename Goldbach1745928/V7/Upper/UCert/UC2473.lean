import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2473 : UTree := .out

theorem chk2473 : UTree.chk ⟨(539707787/3221225472 : ℚ), (270592813/1610612736 : ℚ), (19/384 : ℚ), (270592813/1610612736 : ℚ), (542663465/3221225472 : ℚ), (19/192 : ℚ)⟩ t2473 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
