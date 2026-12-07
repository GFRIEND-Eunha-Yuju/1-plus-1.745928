import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2237 : UTree := .out

theorem chk2237 : UTree.chk ⟨(174292073/1073741824 : ℚ), (4095811/25165824 : ℚ), (19/384 : ℚ), (4095811/25165824 : ℚ), (525651397/3221225472 : ℚ), (19/192 : ℚ)⟩ t2237 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
