import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t99 : UTree := (.split 2 (19/3072 : ℚ) (.split 2 (19/6144 : ℚ) (.split 2 (19/12288 : ℚ) .out (.leaf ⟨2, 0, 0, 3, 549478, 0, 0, 0, 80, 31⟩)) (.leaf ⟨2, 0, 0, 3, 549478, 0, 0, 0, 39, 31⟩)) (.split 2 (1729/196608 : ℚ) (.leaf ⟨2, 0, 0, 3, 549478, 0, 0, 0, 27, 31⟩) (.split 2 (43681/4194304 : ℚ) (.split 0 (1729/12288 : ℚ) (.leaf ⟨2, 0, 4, 1, 0, 0, 0, 0, 32, 31⟩) (.leaf ⟨2, 0, 0, 3, 570352, 0, 0, 0, 25, 31⟩)) (.split 0 (1729/12288 : ℚ) (.leaf ⟨2, 0, 4, 1, 0, 0, 0, 0, 27, 31⟩) (.split 2 (9149507/805306368 : ℚ) (.split 0 (43681/262144 : ℚ) (.leaf ⟨2, 0, 4, 1, 0, 0, 0, 0, 27, 31⟩) (.leaf ⟨2, 0, 0, 3, 583313, 0, 0, 0, 24, 31⟩)) (.split 0 (43681/262144 : ℚ) (.leaf ⟨2, 0, 4, 1, 0, 0, 0, 0, 25, 31⟩) (.split 1 (1729/24576 : ℚ) (.leaf ⟨2, 0, 0, 3, 583313, 0, 0, 0, 24, 18⟩) (.leaf ⟨2, 0, 0, 3, 583313, 0, 0, 0, 22, 17⟩))))))))

theorem chk99 : UTree.chk ⟨(19/192 : ℚ), (19/384 : ℚ), 0, (19/96 : ℚ), (19/192 : ℚ), (19/1536 : ℚ)⟩ t99 = some 3416595876 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
