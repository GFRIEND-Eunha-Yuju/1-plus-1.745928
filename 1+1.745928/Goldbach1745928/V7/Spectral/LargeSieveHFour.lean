import Mathlib

/-!
# L6 leaf: Fourier decay from integrable derivatives (spec1)

`‖𝓕 f ξ‖ · (2π|ξ|)ⁿ ≤ ∫ ‖f⁽ⁿ⁾‖` when `f, …, f⁽ⁿ⁾` are integrable and `f, …, f⁽ⁿ⁻¹⁾` are
differentiable (iterating Mathlib's `Real.fourier_deriv`).
-/

open MeasureTheory FourierTransform Real

namespace Goldbach1745928.V7.Spectral.L6

lemma norm_fourier_le_int (f : ℝ → ℂ) (ξ : ℝ) : ‖𝓕 f ξ‖ ≤ ∫ t, ‖f t‖ := by
  rw [Real.fourier_real_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext t
  rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]

lemma fourier_iter_eq (f : ℝ → ℂ) (n : ℕ)
    (hint : ∀ k ≤ n, Integrable (deriv^[k] f)) (hdiff : ∀ k < n, Differentiable ℝ (deriv^[k] f))
    (ξ : ℝ) : 𝓕 (deriv^[n] f) ξ = (2 * π * Complex.I * ξ) ^ n * 𝓕 f ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Real.fourier_deriv (hint n (by omega)) (hdiff n (by omega))
      (by simpa [Function.iterate_succ_apply'] using hint (n + 1) le_rfl)]
    simp only [smul_eq_mul]
    rw [ih (fun k hk => hint k (by omega)) (fun k hk => hdiff k (by omega))]
    ring

theorem fourier_decay (f : ℝ → ℂ) (n : ℕ)
    (hint : ∀ k ≤ n, Integrable (deriv^[k] f)) (hdiff : ∀ k < n, Differentiable ℝ (deriv^[k] f))
    (ξ : ℝ) : ‖𝓕 f ξ‖ * (2 * π * |ξ|) ^ n ≤ ∫ t, ‖deriv^[n] f t‖ := by
  have h := fourier_iter_eq f n hint hdiff ξ
  have hn : ‖(2 * π * Complex.I * ξ) ^ n‖ = (2 * π * |ξ|) ^ n := by
    rw [norm_pow]; congr 1
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pi_pos]; ring
  calc ‖𝓕 f ξ‖ * (2 * π * |ξ|) ^ n = ‖𝓕 (deriv^[n] f) ξ‖ := by
        rw [h, norm_mul, hn, mul_comm]
    _ ≤ _ := norm_fourier_le_int _ ξ

end Goldbach1745928.V7.Spectral.L6
