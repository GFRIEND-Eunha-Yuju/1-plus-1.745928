import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2749 : UTree := (.leaf ⟨3, 0, 0, 0, 0, 0, 0, 0, 0, 7⟩)

theorem chk2749 : UTree.chk ⟨(610739363/3221225472 : ℚ), (9149507/50331648 : ℚ), (2571327/33554432 : ℚ), (19/96 : ℚ), (610739363/3221225472 : ℚ), (43681/524288 : ℚ)⟩ t2749 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
