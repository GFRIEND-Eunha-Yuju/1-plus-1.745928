import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1263 : UTree := .out

theorem chk1263 : UTree.chk ⟨(6489469/50331648 : ℚ), (417621995/3221225472 : ℚ), (19/384 : ℚ), (417621995/3221225472 : ℚ), (419917993/3221225472 : ℚ), (19/192 : ℚ)⟩ t1263 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
