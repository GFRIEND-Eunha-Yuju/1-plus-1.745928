import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2481 : UTree := .out

theorem chk2481 : UTree.chk ⟨(542663465/3221225472 : ℚ), (68017663/402653184 : ℚ), (19/384 : ℚ), (68017663/402653184 : ℚ), (545619143/3221225472 : ℚ), (19/192 : ℚ)⟩ t2481 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
