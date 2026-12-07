import Goldbach1745928.V7.Spectral.LargeSieveHCx4

/-!
# L6'': `‖H_K(u)‖ ≤ C e^{-5u/2}/u²` uniformly in `K ≥ 1`

Contour shift to `Im z = 5/4` (`ksF_shift`) and two integrations by parts along the line
(`fourier_decay`).
-/

noncomputable section

open Complex Real MeasureTheory FourierTransform

namespace Goldbach1745928.V7.Spectral.L6c

open L6

lemma hasDerivAt_gl (K t : ℝ) : HasDerivAt (gl K) (cG1 K (ln t)) t :=
  hasDerivAt_line (f := cG0 K) (f' := cG1 K) (hasDerivAt_cG0 K (good_ln t))

lemma hasDerivAt_gl1 (K t : ℝ) : HasDerivAt (fun s => cG1 K (ln s)) (cG2 K (ln t)) t :=
  hasDerivAt_line (f := cG1 K) (f' := cG2 K) (hasDerivAt_cG1 K (good_ln t))

lemma deriv_gl (K : ℝ) : deriv (gl K) = fun s => cG1 K (ln s) :=
  funext fun t => (hasDerivAt_gl K t).deriv

lemma deriv_gl1 (K : ℝ) : deriv (fun s => cG1 K (ln s)) = fun s => cG2 K (ln s) :=
  funext fun t => (hasDerivAt_gl1 K t).deriv

lemma deriv2_gl (K : ℝ) : deriv^[2] (gl K) = fun s => cG2 K (ln s) := by
  show deriv (deriv (gl K)) = _; rw [deriv_gl, deriv_gl1]

section wt
variable {K : ℝ} (hK : 1 ≤ K)
include hK

lemma gl_hint : ∀ k ≤ 2, Integrable (deriv^[k] (gl K)) := by
  have hK0 : 0 < K := by linarith
  have hM := integrable_gMaj.comp_div hK0.ne'
  intro k hk
  interval_cases k
  · have hc : Continuous (gl K) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gl K t).continuousAt
    exact (hM.const_mul (cE * (16 * K ^ 2))).mono' hc.aestronglyMeasurable
      (ae_of_all _ (fun t => by simpa [gl, mul_assoc] using cG0_le hK t))
  · show Integrable (deriv (gl K))
    rw [deriv_gl]
    have hc : Continuous (fun s => cG1 K (ln s)) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gl1 K t).continuousAt
    exact (hM.const_mul (cE * (21 + 32 * π) * (4 * K ^ 2))).mono' hc.aestronglyMeasurable
      (ae_of_all _ (fun t => by simpa [mul_assoc] using cG1_le hK t))
  · rw [deriv2_gl]
    have hm : AEStronglyMeasurable (fun s => cG2 K (ln s)) volume := by
      rw [← deriv_gl1]; exact (measurable_deriv _).aestronglyMeasurable
    exact ((integrable_inv_one_add_sq.const_mul (cE * CF2)).add
      ((integrable_gMaj_div hK0).const_mul (cE * CG2))).mono' hm
      (ae_of_all _ (fun t => by simpa [mul_assoc, div_eq_mul_inv] using cG2_le hK t))

lemma int_cG2_le : ∫ t, ‖cG2 K (ln t)‖ ≤ cE * CF2 * π + cE * CG2 * ∫ s, gMaj s := by
  have hK0 : 0 < K := by linarith
  have i2 : Integrable (fun s => cG2 K (ln s)) := by
    have := gl_hint hK 2 le_rfl
    rwa [deriv2_gl] at this
  have ib := (integrable_inv_one_add_sq.const_mul (cE * CF2)).add
      ((integrable_gMaj_div hK0).const_mul (cE * CG2))
  refine (integral_mono i2.norm ib (fun t => by
    simpa [mul_assoc, div_eq_mul_inv] using cG2_le hK t)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_inv_one_add_sq.const_mul _)
      ((integrable_gMaj_div hK0).const_mul _), integral_const_mul, integral_const_mul,
    integral_univ_inv_one_add_sq, integral_gMaj_div hK0]

end wt

lemma ksF_ln (K u t : ℝ) :
    ksF K u (ln t) = ((Real.exp (-(5 / 2 * u)) : ℝ) : ℂ) *
      (Complex.exp (((2 * π * (t * (u / π)) : ℝ) : ℂ) * I) * gl K t) := by
  have hne : ln t ≠ I / 2 := by
    intro h; have := congrArg Complex.im h; simp [ln] at this; norm_num at this
  have hg := good_ln t
  rw [ksF_eq K u hne]
  unfold gl cG0 cF0 cP cT cg cw ksKernel
  have h4 := hg.2
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : Complex.exp (2 * I * ln t * u) =
      Complex.exp (((-(5 / 2 * u)) : ℝ) : ℂ) *
        Complex.exp (((2 * π * (t * (u / π)) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; unfold ln; push_cast; field_simp
    linear_combination 20 * (u : ℂ) * I_sq
  rw [e1, Complex.ofReal_exp]
  field_simp
  ring

lemma ksH_eq_fourier {K : ℝ} (hK : 1 ≤ K) {u : ℝ} (hu : 0 ≤ u) :
    ksH K u = ((Real.exp (-(5 / 2 * u)) : ℝ) : ℂ) * 𝓕 (gl K) (-(u / π)) := by
  rw [ksH_eq_integral_ksF K u hK, ksF_shift K u hK hu, Real.fourier_real_eq,
    ← integral_const_mul]
  congr 1; funext t
  rw [show ((t : ℂ) + ((5 / 4 : ℝ) : ℂ) * I) = ln t from rfl, ksF_ln, Circle.smul_def,
    Real.fourierChar_apply, smul_eq_mul]
  congr 3; ring_nf

/-- `K`-free constant of L6''. -/
def hC2 : ℝ := (cE * CF2 * π + cE * CG2 * ∫ s, gMaj s) / 4

/-- **L6''**: `‖H_K(u)‖ ≤ hC2 e^{-5u/2} / u²` for `u > 0`, uniformly in `K ≥ 1`. -/
theorem ksH_le_exp_inv_sq {K : ℝ} (hK : 1 ≤ K) {u : ℝ} (hu : 0 < u) :
    ‖ksH K u‖ ≤ hC2 * Real.exp (-(5 / 2 * u)) / u ^ 2 := by
  have hdiff : ∀ k < 2, Differentiable ℝ (deriv^[k] (gl K)) := by
    intro k hk
    interval_cases k
    · exact fun t => (hasDerivAt_gl K t).differentiableAt
    · show Differentiable ℝ (deriv (gl K))
      rw [deriv_gl]; exact fun t => (hasDerivAt_gl1 K t).differentiableAt
  have hd := L6.fourier_decay (gl K) 2 (gl_hint hK) hdiff (-(u / π))
  rw [deriv2_gl] at hd
  have hI := int_cG2_le hK
  have hx : 2 * π * |-(u / π)| = 2 * u := by
    rw [abs_neg, abs_div, abs_of_pos hu, abs_of_pos Real.pi_pos]; field_simp
  rw [hx] at hd
  rw [ksH_eq_fourier hK hu.le, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hE := Real.exp_pos (-(5 / 2 * u))
  rw [le_div_iff₀ (by positivity)]
  unfold hC2
  have : ‖𝓕 (gl K) (-(u / π))‖ * u ^ 2 ≤ (cE * CF2 * π + cE * CG2 * ∫ s, gMaj s) / 4 := by
    nlinarith
  calc Real.exp (-(5 / 2 * u)) * ‖𝓕 (gl K) (-(u / π))‖ * u ^ 2 =
      Real.exp (-(5 / 2 * u)) * (‖𝓕 (gl K) (-(u / π))‖ * u ^ 2) := by ring
    _ ≤ Real.exp (-(5 / 2 * u)) * ((cE * CF2 * π + cE * CG2 * ∫ s, gMaj s) / 4) :=
        mul_le_mul_of_nonneg_left this hE.le
    _ = _ := by ring

end Goldbach1745928.V7.Spectral.L6c
