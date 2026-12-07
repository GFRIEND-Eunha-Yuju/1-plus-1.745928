import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t764 : UTree := .out

theorem chk764 : UTree.chk ⟨(2571327/16777216 : ℚ), (171516895/1073741824 : ℚ), (19/768 : ℚ), (171516895/1073741824 : ℚ), (43681/262144 : ℚ), (19/384 : ℚ)⟩ t764 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
