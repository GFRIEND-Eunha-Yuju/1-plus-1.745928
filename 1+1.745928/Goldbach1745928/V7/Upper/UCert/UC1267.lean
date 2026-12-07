import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1267 : UTree := .out

theorem chk1267 : UTree.chk ⟨(417621995/3221225472 : ℚ), (69794999/536870912 : ℚ), (19/384 : ℚ), (69794999/536870912 : ℚ), (419917993/3221225472 : ℚ), (19/192 : ℚ)⟩ t1267 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
