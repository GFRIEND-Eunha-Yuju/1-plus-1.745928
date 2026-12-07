import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t1175 : UTree := .out

theorem chk1175 : UTree.chk ⟨(396958051/3221225472 : ℚ), (100387507/805306368 : ℚ), (19/384 : ℚ), (100387507/805306368 : ℚ), (50767753/402653184 : ℚ), (19/192 : ℚ)⟩ t1175 = some 0 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
