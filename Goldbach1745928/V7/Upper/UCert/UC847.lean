import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t847 : UTree := .out

theorem chk847 : UTree.chk ⟨(9149507/50331648 : ℚ), (24923079/134217728 : ℚ), (19/768 : ℚ), (24923079/134217728 : ℚ), (610739363/3221225472 : ℚ), (19/384 : ℚ)⟩ t847 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
