import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t198 : UTree := .out

theorem chk198 : UTree.chk ⟨(19/192 : ℚ), (443470469/6442450944 : ℚ), (448358713/6442450944 : ℚ), (19/96 : ℚ), (448358713/6442450944 : ℚ), (1729/24576 : ℚ)⟩ t198 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
