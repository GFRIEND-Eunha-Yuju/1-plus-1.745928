import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t3145 : UTree := (.leaf ⟨3, 3, 0, 0, 0, 0, 0, 0, 0, 17⟩)

theorem chk3145 : UTree.chk ⟨(1729/12288 : ℚ), (1729/12288 : ℚ), (1729/12288 : ℚ), (19/96 : ℚ), (19/96 : ℚ), (19/96 : ℚ)⟩ t3145 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
