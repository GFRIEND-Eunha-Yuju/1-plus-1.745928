import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t3136 : UTree := (.leaf ⟨3, 0, 0, 0, 0, 0, 0, 0, 0, 7⟩)

theorem chk3136 : UTree.chk ⟨(157612961/1073741824 : ℚ), (1729/12288 : ℚ), (92701/786432 : ℚ), (2571327/16777216 : ℚ), (157612961/1073741824 : ℚ), (1729/12288 : ℚ)⟩ t3136 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
