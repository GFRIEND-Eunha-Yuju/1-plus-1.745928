import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t3117 : UTree := (.leaf ⟨3, 0, 0, 0, 0, 0, 0, 0, 0, 12⟩)

theorem chk3117 : UTree.chk ⟨(43681/262144 : ℚ), (92701/786432 : ℚ), (5441923/50331648 : ℚ), (19/96 : ℚ), (1729/12288 : ℚ), (92701/786432 : ℚ)⟩ t3117 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
