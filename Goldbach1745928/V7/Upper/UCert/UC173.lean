import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t173 : UTree := .out

theorem chk173 : UTree.chk ⟨(19/192 : ℚ), (6489469/100663296 : ℚ), (69986329/1073741824 : ℚ), (19/96 : ℚ), (69986329/1073741824 : ℚ), (212254985/3221225472 : ℚ)⟩ t173 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
