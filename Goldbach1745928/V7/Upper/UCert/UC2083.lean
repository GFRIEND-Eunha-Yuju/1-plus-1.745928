import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2083 : UTree := .out

theorem chk2083 : UTree.chk ⟨(80978969/536870912 : ℚ), (487177309/3221225472 : ℚ), (19/384 : ℚ), (487177309/3221225472 : ℚ), (122120201/805306368 : ℚ), (19/192 : ℚ)⟩ t2083 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
