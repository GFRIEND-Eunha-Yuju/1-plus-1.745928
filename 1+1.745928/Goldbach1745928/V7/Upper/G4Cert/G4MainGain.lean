import Goldbach1745928.V7.Upper.G4Cert.G4Main
import Goldbach1745928.V7.Upper.Num.G4Mark

/-! The production `G₄` certificate (627140 leaves, gain ≥ 0.028177). -/

namespace Goldbach1745928.V7.Upper.Num

theorem g4main_gain : ∃ g : FourthMark, g.Valid ∧ g.Boxed ∧
    (28177344845146252 / 10 ^ 18 : ℝ) ≤ G4Gain Sieve.vF g := by
  obtain ⟨h1, h2, h3⟩ := tree_gain G4Main_chk
  refine ⟨_, h1, h2, le_trans (le_of_eq ?_) h3⟩
  norm_num

end Goldbach1745928.V7.Upper.Num
