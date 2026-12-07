import Goldbach1745928.V7.Spectral.LargeSieveModuli

/-!
# The per-block majorant (owner: spec1)

`blockMaj q N θ G = 2e⁶((6N + 2X/G)/G + 3 λ(G) X min(1, X/G)/q)`, `X = 16πθN`,
`λ(G) = 2⌈log₂(G²/q)⌉ + 12` (the logarithmic factor of `largeSieveBound N (q/G²)`).
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral

/-- `λ(G) = 2⌈log₂(1/δ)⌉ + 12` with `δ = q/G²`. -/
def lsLam (q : ℕ) (G : ℝ) : ℝ :=
  2 * (Nat.ceil (Real.log (1 / ((q : ℝ) / G ^ 2)) / Real.log 2) : ℝ) + 12

lemma largeSieveBound_eq (L q : ℕ) (G : ℝ) :
    AnalyticNumberTheory.LargeSieve.largeSieveBound L ((q : ℝ) / G ^ 2) =
      L + lsLam q G * (G ^ 2 / q) := by
  unfold AnalyticNumberTheory.LargeSieve.largeSieveBound lsLam
  rw [div_div_eq_mul_div]
  ring

/-- The per-block majorant. -/
def blockMaj (q : ℕ) (N θ G : ℝ) : ℝ :=
  2 * Real.exp 6 * ((6 * N + 2 * (16 * Real.pi * θ * N) / G) / G +
    3 * lsLam q G * (16 * Real.pi * θ * N) * min 1 ((16 * Real.pi * θ * N) / G) / q)

end Goldbach1745928.V7.Spectral
