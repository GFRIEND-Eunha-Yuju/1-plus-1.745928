import Goldbach1745928.V7.Spectral.LargeSieveSigma
import Goldbach1745928.V7.Spectral.LargeSieveHoloRemSum
import Goldbach1745928.V7.Spectral.LargeSieveHoloLin

/-!
# Holomorphic part, large moduli `γ > 64πN` (owner: spec1)

`besselRem ℓ x = J_ℓ(x) − [ℓ = 1] x/2` has a power series starting at `x³`, separable in
`m, n, γ` (as `blockA`), cost `Y³`, `Y = 16πN/G ≤ 1/4`: per block
`(2/G) Y³ (3N + λ(G) G²/q)`, summed over `G > 64πN`: `≪ 1 + N^{1+δ}/q`.
The linear term (`ℓ = 1`, `k = 2`) is NOT summable over blocks without cancellation in
each `S(m,n;γ)`: `linBlock_le` needs the Weil bound at both Lichtman cusps
(`∞`: `norm_kloostermanSum_one_le`; `1/s`: `S_{1/s,1/s}` as a classical sum).
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- `J_ℓ(x) − [ℓ = 1] x/2`. -/
def besselRem (ℓ : ℕ) (x : ℝ) : ℂ := besselJ (ℓ : ℂ) x - if ℓ = 1 then ((x / 2 : ℝ) : ℂ) else 0

theorem remBlock_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N →
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ), (∀ γ ∈ F, 64 * Real.pi * N < (γ : ℝ)) →
        ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
              besselRem ℓ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ))‖ ≤
          C * (1 + μ * N ^ (1 + δ)) * l2sq N a := by
  obtain ⟨C, hC0, hC⟩ := remBlock_proved δ hδ hδ1
  refine ⟨C, hC0, fun q σ μ hc N hN ℓ hℓ a F hF => ?_⟩
  have h := hC q σ μ hc N hN ℓ hℓ a F hF
  simp only [remW, Int.cast_natCast] at h
  exact h

theorem linBlock_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ), (∀ γ ∈ F, 64 * Real.pi * N < (γ : ℝ)) →
        ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
              (((4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) / 2 : ℝ) : ℂ))‖ ≤
          C * (1 + μ * N ^ (1 + δ)) * l2sq N a := by
  obtain ⟨C, hC0, hC⟩ := linBlock_proved δ hδ hδ1
  refine ⟨C, hC0, fun q σ μ hc N hN a F hF => ?_⟩
  have h := hC q σ μ hc N hN a F hF
  simp only [linW, Int.cast_natCast] at h
  exact h

end Goldbach1745928.V7.Spectral
