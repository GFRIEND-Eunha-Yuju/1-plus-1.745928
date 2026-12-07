import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t131 : UTree := .out

theorem chk131 : UTree.chk ⟨(19/192 : ℚ), (363502243/6442450944 : ℚ), (371602741/6442450944 : ℚ), (19/96 : ℚ), (371602741/6442450944 : ℚ), (92701/1572864 : ℚ)⟩ t131 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
