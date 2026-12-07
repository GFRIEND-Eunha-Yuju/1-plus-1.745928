import Goldbach1745928.V7.Spectral.Thm102Prod

/-!
# Spectral layer, Theorem 10.2: derivatives of `v̂` (owner: yuju)

For `v` continuous, `|v| ≤ 1`, `tsupport v ⊆ [-2D, 2D]`:
`v̂ = ft v` is smooth and `|∂^n v̂(ξ)| ≤ (4πD)^n · 4D` (`ft_deriv_bound`).
-/

noncomputable section

open Complex Set MeasureTheory FourierTransform

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma ft_eq_fourier (v : ℝ → ℂ) : Thm102P.ft v = 𝓕 v := by
  funext ξ
  rw [Real.fourier_real_eq_integral_exp_smul, Thm102P.ft]
  congr 1; funext t
  rw [smul_eq_mul, mul_comm, eAdd]
  congr 2; push_cast; ring

theorem ft_deriv_bound {v : ℝ → ℂ} (hv : Continuous v) {D : ℝ} (hD : 0 ≤ D)
    (hs : tsupport v ⊆ Icc (-(2 * D)) (2 * D)) (hv1 : ∀ t, ‖v t‖ ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (Thm102P.ft v) ∧
      ∀ (n : ℕ) (ξ : ℝ), ‖iteratedDeriv n (Thm102P.ft v) ξ‖ ≤
        (4 * Real.pi * D) ^ n * (4 * D) := by
  have hcs : HasCompactSupport v :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hs
  have hint1 : ∀ n : ℕ, Integrable (fun x : ℝ => ‖x‖ ^ n * ‖v x‖) := fun n =>
    ((continuous_norm.pow n).mul hv.norm).integrable_of_hasCompactSupport hcs.norm.mul_left
  have hint2 : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n • v x) := fun n =>
    ((continuous_id.pow n).smul hv).integrable_of_hasCompactSupport hcs.smul_left
  rw [ft_eq_fourier]
  refine ⟨Real.contDiff_fourier (fun n _ => hint1 n), fun n ξ => ?_⟩
  rw [Real.iteratedDeriv_fourier (N := (⊤ : ℕ∞)) (fun n _ => hint2 n) (by exact_mod_cast le_top),
    Real.fourier_real_eq_integral_exp_smul]
  set h : ℝ → ℂ := fun x => Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) •
    ((-2 * ↑Real.pi * Complex.I * ↑x) ^ n • v x) with hh
  have hzero : ∀ x ∉ Icc (-(2 * D)) (2 * D), h x = 0 := by
    intro x hx
    have : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hx (hs h'))
    simp [hh, this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hb : ∀ x ∈ Icc (-(2 * D)) (2 * D), ‖h x‖ ≤ (4 * Real.pi * D) ^ n := by
    intro x hx
    have hx' : |x| ≤ 2 * D := abs_le.mpr hx
    rw [hh, norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
    have h1 : ‖(-2 * ↑Real.pi * Complex.I * ↑x : ℂ)‖ = 2 * Real.pi * |x| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, norm_neg,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      ring
    rw [h1]
    calc (2 * Real.pi * |x|) ^ n * ‖v x‖ ≤ (2 * Real.pi * |x|) ^ n * 1 :=
          mul_le_mul_of_nonneg_left (hv1 x) (by positivity)
      _ ≤ (4 * Real.pi * D) ^ n := by
          rw [mul_one]
          apply pow_le_pow_left₀ (by positivity)
          nlinarith [Real.pi_pos]
  refine (norm_setIntegral_le_of_norm_le_const (by simp) hb).trans (le_of_eq ?_)
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

end Thm102S

end Goldbach1745928.V7.Spectral
