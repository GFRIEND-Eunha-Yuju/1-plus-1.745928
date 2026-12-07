import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1978 : UTree := .out

theorem chk1978 : UTree.chk ⟨(75949327/536870912 : ℚ), (456920455/3221225472 : ℚ), (19/384 : ℚ), (456920455/3221225472 : ℚ), (114536237/805306368 : ℚ), (19/192 : ℚ)⟩ t1978 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
