import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2152 : UTree := .out

theorem chk2152 : UTree.chk ⟨(2571327/16777216 : ℚ), (166302915/1073741824 : ℚ), (19/384 : ℚ), (166302915/1073741824 : ℚ), (504122725/3221225472 : ℚ), (19/192 : ℚ)⟩ t2152 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
