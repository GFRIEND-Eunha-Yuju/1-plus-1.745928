import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t86 : UTree := (.split 2 (19/3072 : ℚ) (.split 2 (19/6144 : ℚ) (.split 2 (19/12288 : ℚ) .out (.leaf ⟨2, 0, 0, 3, 549478, 0, 0, 0, 96, 31⟩)) (.leaf ⟨2, 0, 0, 3, 549478, 0, 0, 0, 47, 31⟩)) (.split 2 (1729/196608 : ℚ) (.leaf ⟨2, 0, 0, 3, 549478, 0, 0, 0, 33, 31⟩) (.split 2 (43681/4194304 : ℚ) (.leaf ⟨2, 0, 0, 3, 549478, 0, 0, 0, 28, 31⟩) (.split 0 (1729/12288 : ℚ) (.leaf ⟨2, 0, 2, 0, 0, 0, 0, 0, 31, 31⟩) (.leaf ⟨2, 0, 0, 3, 570352, 0, 0, 0, 25, 31⟩)))))

theorem chk86 : UTree.chk ⟨(19/192 : ℚ), (19/768 : ℚ), 0, (19/96 : ℚ), (19/384 : ℚ), (19/1536 : ℚ)⟩ t86 = some 672424811 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
