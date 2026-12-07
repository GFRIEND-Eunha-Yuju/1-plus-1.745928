import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2665 : UTree := (.leaf ⟨3, 0, 0, 0, 0, 0, 0, 0, 0, 9⟩)

theorem chk2665 : UTree.chk ⟨(9149507/50331648 : ℚ), (43681/262144 : ℚ), (43681/524288 : ℚ), (19/96 : ℚ), (9149507/50331648 : ℚ), (19/192 : ℚ)⟩ t2665 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
