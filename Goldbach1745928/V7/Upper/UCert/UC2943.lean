import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2943 : UTree := .out

theorem chk2943 : UTree.chk ⟨(6489469/50331648 : ℚ), (419917993/3221225472 : ℚ), (19/192 : ℚ), (419917993/3221225472 : ℚ), (424509989/3221225472 : ℚ), (92701/786432 : ℚ)⟩ t2943 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
