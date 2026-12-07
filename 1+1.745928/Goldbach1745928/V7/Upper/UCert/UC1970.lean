import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1970 : UTree := .out

theorem chk1970 : UTree.chk ⟨(1729/12288 : ℚ), (454471469/3221225472 : ℚ), (19/384 : ℚ), (454471469/3221225472 : ℚ), (75949327/536870912 : ℚ), (19/192 : ℚ)⟩ t1970 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
