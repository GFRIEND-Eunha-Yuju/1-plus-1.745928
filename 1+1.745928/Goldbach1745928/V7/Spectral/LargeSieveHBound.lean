import Goldbach1745928.V7.Spectral.LargeSieveHFour
import Goldbach1745928.V7.Spectral.LargeSieveHPhi
import Goldbach1745928.V7.Spectral.LargeSieveHGauss
import Goldbach1745928.V7.Spectral.LargeSieveHZero

/-!
# L6: `|H_K(u)| ≤ C / u²` uniformly in `K ≥ 1` (spec1)

`h_K(t) t tanh(πt) = φ(t) g_K(t)` with `φ = rP0 · tanh(π·)` and `g_K = e^{-t²/K²}`.
`F := φ g_K` (complex), `F'' = φ'' g + 2 φ' g₁ + φ g₂`, and
`∫ |F''| ≤ 800π + 684 ∫ gMaj` (independent of `K`).  Since `H_K(u) = Re 𝓕F(u/π)`,
`fourier_decay` with `n = 2` gives `|H_K(u)| ≤ (800π + 684∫gMaj) / (4u²)`.
-/

open Real MeasureTheory FourierTransform

namespace Goldbach1745928.V7.Spectral.L6

noncomputable def hF (K t : ℝ) : ℂ := ((qD0 rP0 t * gG K t : ℝ) : ℂ)
noncomputable def hF1 (K t : ℝ) : ℂ :=
  ((qD1 rP0 rP1 t * gG K t + qD0 rP0 t * gG1 K t : ℝ) : ℂ)
noncomputable def hF2 (K t : ℝ) : ℂ :=
  ((qD2 rP0 rP1 rP2 t * gG K t + 2 * (qD1 rP0 rP1 t * gG1 K t) + qD0 rP0 t * gG2 K t : ℝ) : ℂ)

lemma hasDerivAt_hF (K t : ℝ) : HasDerivAt (hF K) (hF1 K t) t := by
  have := ((hasDerivAt_qD0 hasDerivAt_rP0 t).mul (hasDerivAt_gG K t)).ofReal_comp
  refine this.congr_deriv ?_
  simp only [hF1]

lemma hasDerivAt_hF1 (K t : ℝ) : HasDerivAt (hF1 K) (hF2 K t) t := by
  have := (((hasDerivAt_qD1 hasDerivAt_rP0 hasDerivAt_rP1 t).mul (hasDerivAt_gG K t)).add
    ((hasDerivAt_qD0 hasDerivAt_rP0 t).mul (hasDerivAt_gG1 K t))).ofReal_comp
  refine this.congr_deriv ?_
  simp only [hF2]; push_cast; ring

lemma deriv_hF (K : ℝ) : deriv (hF K) = hF1 K := funext fun t => (hasDerivAt_hF K t).deriv
lemma deriv_hF1 (K : ℝ) : deriv (hF1 K) = hF2 K := funext fun t => (hasDerivAt_hF1 K t).deriv

section wt
variable {K : ℝ} (hK : 1 ≤ K) (t : ℝ)
include hK

lemma gG_wt0 : (1 + |t|) * gG K t ≤ 2 * K * gMaj (t / K) := by
  have hK0 : 0 < K := by linarith
  set s := t / K with hs
  have ht : t = K * s := by rw [hs]; field_simp
  have Ep := Real.exp_pos (-s ^ 2)
  have a0 := abs_nonneg s
  have a1 : |s| ≤ 1 + s ^ 2 := by nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
  have a3 : (1 : ℝ) ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  have h33 : 1 + s ^ 2 ≤ (1 + s ^ 2) ^ 3 := le_self_pow₀ a3 (by norm_num)
  unfold gMaj
  rw [gG_eq, ← hs, ht, abs_mul, abs_of_pos hK0]
  have b : 1 + K * |s| ≤ 2 * K * (1 + s ^ 2) ^ 3 := by nlinarith
  calc (1 + K * |s|) * Real.exp (-s ^ 2) ≤ 2 * K * (1 + s ^ 2) ^ 3 * Real.exp (-s ^ 2) := by
        gcongr
    _ = _ := by ring

lemma gG1_wt0 : (1 + |t|) * |gG1 K t| ≤ 4 * gMaj (t / K) := by
  have hK0 : 0 < K := by linarith
  set s := t / K with hs
  have ht : t = K * s := by rw [hs]; field_simp
  have Ep := Real.exp_pos (-s ^ 2)
  have a0 := abs_nonneg s
  have a1 : |s| ≤ 1 + s ^ 2 := by nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
  have a3 : (1 : ℝ) ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  have h33 : 1 + s ^ 2 ≤ (1 + s ^ 2) ^ 3 := le_self_pow₀ a3 (by norm_num)
  unfold gG1 gMaj
  rw [gG_eq, ← hs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
    abs_of_pos (by positivity : 0 < 2 / K ^ 2), ht, abs_mul, abs_of_pos hK0]
  have e : (1 + K * |s|) * (2 / K ^ 2 * (K * |s|)) = 2 * |s| * (1 / K + |s|) := by
    field_simp
  have hk : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have b : 2 * |s| * (1 / K + |s|) ≤ 4 * (1 + s ^ 2) ^ 3 := by
    have : 2 * |s| * (1 / K + |s|) ≤ 2 * |s| * (1 + |s|) := by gcongr
    nlinarith [sq_abs s]
  calc (1 + K * |s|) * (2 / K ^ 2 * (K * |s|) * Real.exp (-s ^ 2))
      = 2 * |s| * (1 / K + |s|) * Real.exp (-s ^ 2) := by rw [← e]; ring
    _ ≤ 4 * (1 + s ^ 2) ^ 3 * Real.exp (-s ^ 2) := by gcongr
    _ = _ := by ring

omit hK in
lemma gG_le_gMaj : gG K t ≤ gMaj (t / K) := by
  rw [gG_eq]; unfold gMaj
  have : (1 : ℝ) ≤ (1 + (t / K) ^ 2) ^ 3 := one_le_pow₀ (by nlinarith [sq_nonneg (t / K)])
  nlinarith [Real.exp_pos (-(t / K) ^ 2)]

lemma hF_le : ‖hF K t‖ ≤ 2 * K * gMaj (t / K) := by
  rw [hF, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (gG_pos K t)]
  exact (mul_le_mul_of_nonneg_right (phi0_le t) (gG_pos K t).le).trans (gG_wt0 hK t)

lemma hF1_le : ‖hF1 K t‖ ≤ 25 * gMaj (t / K) := by
  rw [hF1, Complex.norm_real, Real.norm_eq_abs]
  have g0 := gG_pos K t
  have a := abs_add_le (qD1 rP0 rP1 t * gG K t) (qD0 rP0 t * gG1 K t)
  rw [abs_mul, abs_mul, abs_of_pos g0] at a
  have b1 : |qD1 rP0 rP1 t| * gG K t ≤ 21 * gMaj (t / K) :=
    mul_le_mul (phi1_le t) (gG_le_gMaj t) g0.le (by norm_num)
  have b2 : |qD0 rP0 t| * |gG1 K t| ≤ 4 * gMaj (t / K) :=
    (mul_le_mul_of_nonneg_right (phi0_le t) (abs_nonneg _)).trans (gG1_wt0 hK t)
  linarith

lemma hF2_le : ‖hF2 K t‖ ≤ 800 * (1 + t ^ 2)⁻¹ + 684 * (gMaj (t / K) / K) := by
  rw [hF2, Complex.norm_real, Real.norm_eq_abs]
  have g0 := gG_pos K t
  have a := abs_add_three (qD2 rP0 rP1 rP2 t * gG K t) (2 * (qD1 rP0 rP1 t * gG1 K t))
    (qD0 rP0 t * gG2 K t)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos g0, abs_two] at a
  have b1 : |qD2 rP0 rP1 rP2 t| * gG K t ≤ 800 * (1 + t ^ 2)⁻¹ := by
    have := mul_le_mul (phi2_le t) (gG_le_one K t) g0.le (by positivity)
    rw [div_eq_mul_inv] at this; linarith
  have b2 : 2 * (|qD1 rP0 rP1 t| * |gG1 K t|) ≤ 84 * (gMaj (t / K) / K) := by
    have := mul_le_mul (phi1_le t) (gG1_wt hK t) (abs_nonneg _) (by norm_num)
    linarith
  have b3 : |qD0 rP0 t| * |gG2 K t| ≤ 600 * (gMaj (t / K) / K) := by
    have h1 : |qD0 rP0 t| ≤ 2 * |t| + 130 := by have := phi0_le t; linarith [abs_nonneg t]
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (gG2 K t))
    linarith [gG2_wt hK t]
  linarith

omit hK in
lemma continuous_hF (K : ℝ) : Continuous (hF K) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_hF K t).continuousAt

omit hK in
lemma continuous_hF1 (K : ℝ) : Continuous (hF1 K) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_hF1 K t).continuousAt

lemma hint : ∀ k ≤ 2, Integrable (deriv^[k] (hF K)) := by
  have hK0 : 0 < K := by linarith
  have hM := integrable_gMaj.comp_div hK0.ne'
  intro k hk
  interval_cases k
  · exact (hM.const_mul (2 * K)).mono' (continuous_hF K).aestronglyMeasurable
      (ae_of_all _ (hF_le hK))
  · show Integrable (deriv (hF K))
    rw [deriv_hF]
    exact (hM.const_mul 25).mono' (continuous_hF1 K).aestronglyMeasurable
      (ae_of_all _ (hF1_le hK))
  · show Integrable (deriv (deriv (hF K)))
    rw [deriv_hF, deriv_hF1]
    have hm : AEStronglyMeasurable (hF2 K) volume := by
      rw [← deriv_hF1]; exact (measurable_deriv _).aestronglyMeasurable
    exact ((integrable_inv_one_add_sq.const_mul 800).add
      ((integrable_gMaj_div hK0).const_mul 684)).mono' hm (ae_of_all _ (hF2_le hK))

lemma int_hF2_le : ∫ t, ‖hF2 K t‖ ≤ 800 * π + 684 * ∫ s, gMaj s := by
  have hK0 : 0 < K := by linarith
  have i2 : Integrable (hF2 K) := by
    have := hint hK 2 le_rfl
    rwa [show deriv^[2] (hF K) = hF2 K by
      show deriv (deriv (hF K)) = _; rw [deriv_hF, deriv_hF1]] at this
  have ib := (integrable_inv_one_add_sq.const_mul 800).add
      ((integrable_gMaj_div hK0).const_mul 684)
  refine (integral_mono i2.norm ib (fun t => hF2_le hK t)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_inv_one_add_sq.const_mul 800)
      ((integrable_gMaj_div hK0).const_mul 684), integral_const_mul, integral_const_mul,
    integral_univ_inv_one_add_sq, integral_gMaj_div hK0]

end wt

/-- The `K`-free constant: `(800π + 684 ∫ gMaj) / 4`. -/
noncomputable def hC : ℝ := (800 * π + 684 * ∫ s, gMaj s) / 4

lemma hC_nonneg : 0 ≤ hC := by
  unfold hC
  have : 0 ≤ ∫ s, gMaj s := MeasureTheory.integral_nonneg (fun s => gMaj_nonneg s)
  positivity

lemma ksPhi_mul (K t : ℝ) : ksPhi K t * t = qD0 rP0 t * gG K t := by
  unfold ksPhi qD0 rP0 tT rw0 gG
  have : t ^ 2 + 4 ≠ 0 := by positivity
  field_simp
  ring

lemma ksH_re_fourier {K : ℝ} (hK : 1 ≤ K) (u : ℝ) :
    ksH K u = (((𝓕 (hF K) (u / π)).re : ℝ) : ℂ) := by
  rw [ksH_eq_ofReal, Real.fourier_real_eq]
  congr 1
  have hi : Integrable (fun v : ℝ => 𝐞 (-(v * (u / π))) • hF K v) := by
    have := (fourierIntegral_convergent_iff (μ := volume) (f := hF K) (u / π)).2
      (hint hK 0 (by norm_num))
    simpa [real_inner_eq_re_inner, mul_comm] using this
  rw [← RCLike.re_to_complex, ← integral_re hi]
  congr 1; funext t
  rw [ksPhi_mul, Circle.smul_def, Real.fourierChar_apply, hF, smul_eq_mul, RCLike.re_to_complex,
    Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  have := Real.pi_pos.ne'
  rw [show 2 * π * -(t * (u / π)) = -(2 * t * u) by field_simp, Real.cos_neg]
  ring

/-- **L6**: `‖H_K(u)‖ ≤ hC / u²` for `u > 0`, uniformly in `K ≥ 1`. -/
theorem ksH_le_inv_sq {K : ℝ} (hK : 1 ≤ K) {u : ℝ} (hu : 0 < u) :
    ‖ksH K u‖ ≤ hC / u ^ 2 := by
  have hdiff : ∀ k < 2, Differentiable ℝ (deriv^[k] (hF K)) := by
    intro k hk
    interval_cases k
    · exact fun t => (hasDerivAt_hF K t).differentiableAt
    · show Differentiable ℝ (deriv (hF K))
      rw [deriv_hF]; exact fun t => (hasDerivAt_hF1 K t).differentiableAt
  have hd := fourier_decay (hF K) 2 (hint hK) hdiff (u / π)
  have e2 : deriv^[2] (hF K) = hF2 K := by
    show deriv (deriv (hF K)) = _; rw [deriv_hF, deriv_hF1]
  rw [e2] at hd
  have hI := int_hF2_le hK
  have hx : 2 * π * |u / π| = 2 * u := by
    rw [abs_div, abs_of_pos hu, abs_of_pos Real.pi_pos]; field_simp
  rw [hx] at hd
  rw [ksH_re_fourier hK, Complex.norm_real, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [le_div_iff₀ (by positivity)]
  unfold hC
  nlinarith

end Goldbach1745928.V7.Spectral.L6
