import Goldbach1745928.V7.Upper.Num.UTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Goldbach1745928.V7.Upper.Num.UCert

open Goldbach1745928.V7.Upper.Num

def t2857 : UTree := (.leaf ⟨1, 1, 0, 0, 0, 2327, 2000, 0, 1, 7⟩)

theorem chk2857 : UTree.chk ⟨(363502243/3221225472 : ℚ), (363502243/3221225472 : ℚ), (5441923/50331648 : ℚ), (92701/786432 : ℚ), (92701/786432 : ℚ), (363502243/3221225472 : ℚ)⟩ t2857 = some 56399767778751 := by decide +kernel

end Goldbach1745928.V7.Upper.Num.UCert
