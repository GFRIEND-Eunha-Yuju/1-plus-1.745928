import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t681 : UTree := .out

theorem chk681 : UTree.chk ⟨(19/192 : ℚ), (610739363/6442450944 : ℚ), (612414023/6442450944 : ℚ), (19/96 : ℚ), (612414023/6442450944 : ℚ), (614088683/6442450944 : ℚ)⟩ t681 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
