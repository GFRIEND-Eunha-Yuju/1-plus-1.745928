import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t3060 : UTree := (.leaf ⟨3, 0, 0, 0, 0, 0, 0, 0, 0, 9⟩)

theorem chk3060 : UTree.chk ⟨(9149507/50331648 : ℚ), (5441923/50331648 : ℚ), (333063901/3221225472 : ℚ), (19/96 : ℚ), (92701/786432 : ℚ), (5441923/50331648 : ℚ)⟩ t3060 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
