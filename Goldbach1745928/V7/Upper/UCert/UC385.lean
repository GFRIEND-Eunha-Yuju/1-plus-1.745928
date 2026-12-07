import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t385 : UTree := .out

theorem chk385 : UTree.chk ⟨(19/192 : ℚ), (2571327/33554432 : ℚ), (249454363/3221225472 : ℚ), (19/96 : ℚ), (249454363/3221225472 : ℚ), (84020451/1073741824 : ℚ)⟩ t385 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
