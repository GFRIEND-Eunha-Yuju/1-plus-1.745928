import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2572 : UTree := (.leaf ⟨3, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩)

theorem chk2572 : UTree.chk ⟨(190994327/1073741824 : ℚ), (560397533/3221225472 : ℚ), (43681/524288 : ℚ), (9149507/50331648 : ℚ), (190994327/1073741824 : ℚ), (19/192 : ℚ)⟩ t2572 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
