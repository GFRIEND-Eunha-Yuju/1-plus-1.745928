import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t13 : UTree := (.split 2 (19/3072 : ℚ) (.split 2 (19/6144 : ℚ) (.split 2 (19/12288 : ℚ) .out (.leaf ⟨2, 1, 4, 1, 0, 0, 0, 0, 127, 31⟩)) (.leaf ⟨2, 1, 4, 1, 0, 0, 0, 0, 63, 31⟩)) (.leaf ⟨2, 1, 4, 1, 0, 0, 0, 0, 30, 31⟩))

theorem chk13 : UTree.chk ⟨(19/384 : ℚ), (19/384 : ℚ), 0, (19/192 : ℚ), (19/192 : ℚ), (19/1536 : ℚ)⟩ t13 = some 23869376 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
