import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t3144 : UTree := (.split 1 (43681/262144 : ℚ) (.leaf ⟨3, 0, 0, 0, 0, 0, 0, 0, 0, 12⟩) (.leaf ⟨3, 1, 0, 0, 0, 0, 0, 0, 0, 12⟩))

theorem chk3144 : UTree.chk ⟨(43681/262144 : ℚ), (1729/12288 : ℚ), (19/192 : ℚ), (19/96 : ℚ), (19/96 : ℚ), (1729/12288 : ℚ)⟩ t3144 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
