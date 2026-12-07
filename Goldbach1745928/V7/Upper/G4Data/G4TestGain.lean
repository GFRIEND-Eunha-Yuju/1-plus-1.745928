import Goldbach1745928.V7.Upper.G4Data.G4Test
import Goldbach1745928.V7.Upper.Num.G4Mark

/-! End-to-end test of the `G₄` certificate pipeline (16056 leaves, gain ≥ 0.02013). -/

namespace Goldbach1745928.V7.Upper.Num

theorem g4test_gain : ∃ g : FourthMark, g.Valid ∧ g.Boxed ∧
    (20137366539298060 / 10 ^ 18 : ℝ) ≤ G4Gain Sieve.vF g := by
  obtain ⟨h1, h2, h3⟩ := tree_gain G4Test_chk
  refine ⟨_, h1, h2, le_trans (le_of_eq ?_) h3⟩
  norm_num

end Goldbach1745928.V7.Upper.Num
