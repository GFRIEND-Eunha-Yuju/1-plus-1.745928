import Goldbach1745928.V7.Spectral.LargeSieveL8HTsum

/-!
# L8: large moduli `γ > N^{1-ε}` (owner: spec3)

`‖∑_{γ ∈ F} ∑_{m,n∼N} ā_m a_n γ⁻¹ S_{σσ}(m,n;γ) h_K⁺(4π√|mn|/γ)‖ ≤ C μ N^{1+2ε} ‖a‖²`
for every finite set `F` of moduli `γ > N^{1-ε}`, uniformly in `K ≥ 1`
(`large_modulus_bound`), and the `tsum` form over all `γ > N^{1-ε}`
(`large_modulus_bound_tsum`, given summability of the γ-series, as in `kloostermanSide`).
-/

open Real Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral.L8

-- `klTerm` (the γ-term of `kloostermanSide q σ σ m n h_K⁺`) is in `LargeSieveL8HDef`.

/-- **L8**: large moduli, finite sets of moduli. -/
theorem large_modulus_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C N0 : ℝ, 0 < C ∧ ∀ {D : SpectralFamily}, KuznetsovHyp D →
    ∀ {q : ℕ} {σ : SL2R} {μ : ℝ}, LichtmanCusp q σ μ → ∀ {N : ℝ}, N0 ≤ N →
    ∀ {K : ℝ}, 1 ≤ K → ∀ a : ℕ → ℂ, ∀ F : Finset (modulusSet q σ σ),
    (∀ γ ∈ F, N ^ (1 - ε) < (γ : ℝ)) →
    ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * klTerm q σ K m n γ‖ ≤
      C * μ * N ^ (1 + 2 * ε) * l2sq N a :=
  large_modulus_bound_proved hε hε1

/-- **L8**, `tsum` form: the part `γ > N^{1-ε}` of the Kloosterman side. -/
theorem large_modulus_bound_tsum {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C N0 : ℝ, 0 < C ∧ ∀ {D : SpectralFamily}, KuznetsovHyp D →
    ∀ {q : ℕ} {σ : SL2R} {μ : ℝ}, LichtmanCusp q σ μ → ∀ {N : ℝ}, N0 ≤ N →
    ∀ {K : ℝ}, 1 ≤ K → ∀ a : ℕ → ℂ,
    (∀ m ∈ dyadic N, ∀ n ∈ dyadic N,
      Summable (fun γ : modulusSet q σ σ => klTerm q σ K m n γ)) →
    ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ∑' γ : modulusSet q σ σ, (if N ^ (1 - ε) < (γ : ℝ) then klTerm q σ K m n γ else 0)‖ ≤
      C * μ * N ^ (1 + 2 * ε) * l2sq N a :=
  large_modulus_bound_tsum_proved hε hε1

end Goldbach1745928.V7.Spectral.L8
