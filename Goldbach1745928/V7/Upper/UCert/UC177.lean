import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t177 : UTree := .out

theorem chk177 : UTree.chk ⟨(19/192 : ℚ), (6489469/100663296 : ℚ), (212254985/3221225472 : ℚ), (19/96 : ℚ), (212254985/3221225472 : ℚ), (433693981/6442450944 : ℚ)⟩ t177 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
