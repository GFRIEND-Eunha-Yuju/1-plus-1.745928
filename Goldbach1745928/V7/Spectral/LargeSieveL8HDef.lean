import Goldbach1745928.V7.Spectral.LargeSieveL7Small

/-!
# L8: the γ-term of the Kloosterman side (owner: spec3)
-/

open Real

namespace Goldbach1745928.V7.Spectral.L8

/-- The `γ`-term of `kloostermanSide q σ σ m n h_K⁺`. -/
noncomputable def klTerm (q : ℕ) (σ : SL2R) (K : ℝ) (m n : ℤ) (γ : ℝ) : ℂ :=
  (((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
    plusTransform (ksKernel K) (4 * π * Real.sqrt |(m : ℝ) * n| / γ)

end Goldbach1745928.V7.Spectral.L8
