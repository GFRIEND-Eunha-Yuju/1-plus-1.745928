import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t958 : UTree := .out

theorem chk958 : UTree.chk ⟨(344478265/3221225472 : ℚ), (346380659/3221225472 : ℚ), (19/384 : ℚ), (346380659/3221225472 : ℚ), (5441923/50331648 : ℚ), (19/192 : ℚ)⟩ t958 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
