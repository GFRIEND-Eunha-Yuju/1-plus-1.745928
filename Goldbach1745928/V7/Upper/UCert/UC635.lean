import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t635 : UTree := .out

theorem chk635 : UTree.chk ⟨(19/192 : ℚ), (9149507/100663296 : ℚ), (97856935/1073741824 : ℚ), (19/96 : ℚ), (97856935/1073741824 : ℚ), (98119135/1073741824 : ℚ)⟩ t635 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
