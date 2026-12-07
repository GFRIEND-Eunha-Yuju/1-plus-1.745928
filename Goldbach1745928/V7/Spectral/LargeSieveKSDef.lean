import Goldbach1745928.V7.Spectral.Statements

/-!
# The Kim–Sarnak large-sieve kernel (owner: spec1)

`h_K(z) = (z² + 1/4)/(z² + 4) · exp(-z²/K²)`.  It vanishes at `z = ±i/2`, which cancels the
pole of `tanh(πz)` there, so the Mehler–Sonine density
`H_K(u) = ∫ h_K(t) t tanh(πt) cos(2tu) dt` decays like `e^{-5u/2}` (contour shift to
`Im t = 5/4`).  On the spectrum it is `≥ e⁻¹/16` for `|κ| ≤ K` provided exceptional
parameters satisfy `Im κ ≤ 7/64` (Kim–Sarnak).
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

/-- `h_K(z) = (z² + 1/4)/(z² + 4) · exp(-z²/K²)`. -/
def ksKernel (K : ℝ) (z : ℂ) : ℂ :=
  (z ^ 2 + 1 / 4) / (z ^ 2 + 4) * Complex.exp (-(z ^ 2) / (K : ℂ) ^ 2)

/-- The Mehler–Sonine density `H_K(u) = ∫ h_K(t) t tanh(πt) cos(2tu) dt` (exactly the inner
integral of `KuznetsovHyp.mehlerSonine`). -/
def ksH (K u : ℝ) : ℂ :=
  ∫ t : ℝ, ksKernel K t * t * Real.tanh (Real.pi * t) * Real.cos (2 * t * u)

/-- The constant of the reduction: `c₀ = e⁻¹/16`. -/
def ksC0 : ℝ := Real.exp (-1) / 16

end Goldbach1745928.V7.Spectral
