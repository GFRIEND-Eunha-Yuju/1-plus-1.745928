import Goldbach1745928.V7.Spectral.LargeSieveHoloM4

/-!
# Holomorphic strong large sieve, medium moduli (owner: yuju2)

`holoKer_medium`: for moduli `N^{1-ε/4} < γ ≤ 64πN`, the block functional `hBlk` of the
weighted kernel `holoKer (holoS n) (holoWt K)` is `≪_ε (1 + μN^{1+ε}) ‖a‖²`, uniformly in `K`.
Same shape as `holoKer_large`; the small range `γ ≤ N^{1-ε/4}` is yuju's.
Route (notes/yuju.md H5): `holoKer = -(2/π)∫_0^{π/2} g(v) T(cos v)` with
`T θ = hBlk(sin(θx))`, `kernel_split` at `v₀ = 1`, per dyadic block `expBlock1` (bound `L`)
and `expBlockX` (bound `D` on `T'`).
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- **Medium moduli** `N^{1-ε/4} < γ ≤ 64πN` (proved in LargeSieveHoloM1–M4). -/
theorem holoKer_medium (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ),
        (∀ γ ∈ F, N ^ (1 - ε / 4) < (γ : ℝ) ∧ (γ : ℝ) ≤ 64 * Real.pi * N) →
      ∀ K : ℝ, 1 ≤ K → ∀ n : ℕ, (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1 →
        ‖hBlk q σ N a F (holoKer (holoS n) (holoWt K))‖ ≤
          C * (1 + μ * N ^ (1 + ε)) * l2sq N a :=
  holoKer_medium_proved ε hε hε1

end Goldbach1745928.V7.Spectral

