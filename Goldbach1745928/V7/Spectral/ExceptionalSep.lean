import Mathlib

/-!
# Separation of variables by Fourier inversion (owner: spec2)

For a smooth compactly supported `g : ℝ → ℂ`: `g u = ∫ ĝ(ξ) e(ξu) dξ` with
`∫ (1+|ξ|)^k |ĝ(ξ)| dξ < ∞` for every `k` (`ĝ = 𝓕 g` is a Schwartz function).
-/

noncomputable section

open MeasureTheory Complex
open scoped FourierTransform SchwartzMap

namespace Goldbach1745928.V7.Spectral

theorem sep_repr {g : ℝ → ℂ} (hs : HasCompactSupport g) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ G : ℝ → ℂ, Continuous G ∧ (∀ k : ℕ, Integrable (fun ξ => |ξ| ^ k * ‖G ξ‖)) ∧
      ∀ u : ℝ, g u = ∫ ξ, G ξ * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * I) := by
  set f : 𝓢(ℝ, ℂ) := hs.toSchwartzMap hg
  set F : 𝓢(ℝ, ℂ) := 𝓕 f
  refine ⟨F, F.continuous, fun k => ?_, fun u => ?_⟩
  · have := F.integrable_pow_mul volume k
    simpa [Real.norm_eq_abs] using this
  · have h : (𝓕⁻ F : 𝓢(ℝ, ℂ)) u = f u := by simp only [F, FourierPair.fourierInv_fourier_eq]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
    have e : (f : ℝ → ℂ) u = g u := rfl
    rw [← e, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [smul_eq_mul]
    rw [mul_comm, show inner ℝ ξ u = ξ * u by simp [mul_comm]]; ring_nf

end Goldbach1745928.V7.Spectral
