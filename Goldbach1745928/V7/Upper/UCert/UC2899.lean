import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2899 : UTree := .out

theorem chk2899 : UTree.chk ⟨(92701/786432 : ℚ), (5441923/50331648 : ℚ), (44486581/402653184 : ℚ), (1729/12288 : ℚ), (44486581/402653184 : ℚ), (363502243/3221225472 : ℚ)⟩ t2899 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
