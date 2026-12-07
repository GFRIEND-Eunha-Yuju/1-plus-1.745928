import Goldbach1745928.V7.Spectral.LargeSieveHBound

/-!
# L6: the `u`-derivative density `H₁_K(u) = -2∫ h_K(t) t² tanh(πt) sin(2tu) dt` is
`≤ hC3 / u³` uniformly in `K ≥ 1` (spec1)

`h_K(t) t² tanh(πt) = ψ(t) g_K(t)`, `ψ = rQ0 · tanh(π·)`; `G := ψ g_K`,
`G''' = ψ''' g + 3ψ'' g₁ + 3ψ' g₂ + ψ g₃`, `∫|G'''| ≤ 14000π + 8600 ∫ gMaj`, and
`H₁_K(u) = 2 Im 𝓕G(u/π)`; `fourier_decay` with `n = 3`.
-/

open Real MeasureTheory FourierTransform

namespace Goldbach1745928.V7.Spectral.L6

noncomputable def hG (K t : ℝ) : ℂ := ((qD0 rQ0 t * gG K t : ℝ) : ℂ)
noncomputable def hG1 (K t : ℝ) : ℂ :=
  ((qD1 rQ0 rQ1 t * gG K t + qD0 rQ0 t * gG1 K t : ℝ) : ℂ)
noncomputable def hG2 (K t : ℝ) : ℂ :=
  ((qD2 rQ0 rQ1 rQ2 t * gG K t + 2 * (qD1 rQ0 rQ1 t * gG1 K t) + qD0 rQ0 t * gG2 K t : ℝ) : ℂ)
noncomputable def hG3 (K t : ℝ) : ℂ :=
  ((qD3 rQ0 rQ1 rQ2 rQ3 t * gG K t + 3 * (qD2 rQ0 rQ1 rQ2 t * gG1 K t) +
    3 * (qD1 rQ0 rQ1 t * gG2 K t) + qD0 rQ0 t * gG3 K t : ℝ) : ℂ)

lemma hasDerivAt_hG (K t : ℝ) : HasDerivAt (hG K) (hG1 K t) t := by
  have := ((hasDerivAt_qD0 hasDerivAt_rQ0 t).mul (hasDerivAt_gG K t)).ofReal_comp
  refine this.congr_deriv ?_
  simp only [hG1]

lemma hasDerivAt_hG1 (K t : ℝ) : HasDerivAt (hG1 K) (hG2 K t) t := by
  have := (((hasDerivAt_qD1 hasDerivAt_rQ0 hasDerivAt_rQ1 t).mul (hasDerivAt_gG K t)).add
    ((hasDerivAt_qD0 hasDerivAt_rQ0 t).mul (hasDerivAt_gG1 K t))).ofReal_comp
  refine this.congr_deriv ?_
  simp only [hG2]; push_cast; ring

lemma hasDerivAt_hG2 (K t : ℝ) : HasDerivAt (hG2 K) (hG3 K t) t := by
  have := ((((hasDerivAt_qD2 hasDerivAt_rQ0 hasDerivAt_rQ1 hasDerivAt_rQ2 t).mul
    (hasDerivAt_gG K t)).add
    (((hasDerivAt_qD1 hasDerivAt_rQ0 hasDerivAt_rQ1 t).mul (hasDerivAt_gG1 K t)).const_mul 2)).add
    ((hasDerivAt_qD0 hasDerivAt_rQ0 t).mul (hasDerivAt_gG2 K t))).ofReal_comp
  refine this.congr_deriv ?_
  simp only [hG3]; push_cast; ring

lemma deriv_hG (K : ℝ) : deriv (hG K) = hG1 K := funext fun t => (hasDerivAt_hG K t).deriv
lemma deriv_hG1 (K : ℝ) : deriv (hG1 K) = hG2 K := funext fun t => (hasDerivAt_hG1 K t).deriv
lemma deriv_hG2 (K : ℝ) : deriv (hG2 K) = hG3 K := funext fun t => (hasDerivAt_hG2 K t).deriv

lemma continuous_hG (K : ℝ) : Continuous (hG K) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_hG K t).continuousAt
lemma continuous_hG1 (K : ℝ) : Continuous (hG1 K) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_hG1 K t).continuousAt
lemma continuous_hG2 (K : ℝ) : Continuous (hG2 K) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_hG2 K t).continuousAt

/-- Polynomial-Gaussian majorant `(1 + t²)² g_K(t)` (only for integrability, `K`-dependent). -/
noncomputable def pM (K t : ℝ) : ℝ := (1 + t ^ 2) ^ 2 * gG K t

lemma integrable_pM {K : ℝ} (hK : K ≠ 0) : Integrable (pM K) := by
  have hb : 0 < 1 / K ^ 2 := by positivity
  have ip : ∀ n : ℕ, Integrable (fun t : ℝ => t ^ n * gG K t) := by
    intro n
    have := integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
      (by have := n.cast_nonneg (α := ℝ); linarith)
    refine this.congr (ae_of_all _ fun t => ?_)
    simp only [Real.rpow_natCast, gG]; congr 2; ring
  have e : pM K = fun t => t ^ 0 * gG K t + 2 * (t ^ 2 * gG K t) + t ^ 4 * gG K t := by
    ext t; unfold pM; ring
  rw [e]
  exact ((ip 0).add ((ip 2).const_mul 2)).add (ip 4)

section wt
variable {K : ℝ} (hK : 1 ≤ K) (t : ℝ)
include hK

lemma gG1_le_p : |gG1 K t| ≤ 2 * (1 + t ^ 2) * gG K t := by
  have hK0 : 0 < K := by linarith
  have g0 := gG_pos K t
  unfold gG1
  rw [abs_mul, abs_mul, abs_of_pos g0, abs_neg, abs_of_pos (by positivity : 0 < 2 / K ^ 2)]
  have h1 : 2 / K ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have := abs_nonneg t
  calc 2 / K ^ 2 * |t| * gG K t ≤ 2 * (1 + t ^ 2) * gG K t := by gcongr

lemma gG2_le_p : |gG2 K t| ≤ 4 * (1 + t ^ 2) * gG K t := by
  have hK0 : 0 < K := by linarith
  have g0 := gG_pos K t
  unfold gG2
  rw [abs_mul, abs_of_pos g0]
  have hk2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hk4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have a1 : 4 * t ^ 2 / K ^ 4 ≤ 4 * t ^ 2 := div_le_self (by positivity) hk4
  have a2 : 2 / K ^ 2 ≤ 2 := div_le_self (by norm_num) hk2
  have b : |4 * t ^ 2 / K ^ 4 - 2 / K ^ 2| ≤ 4 * (1 + t ^ 2) := by
    rw [abs_le]; constructor
    · have : 0 ≤ 4 * t ^ 2 / K ^ 4 := by positivity
      nlinarith
    · have : 0 ≤ 2 / K ^ 2 := by positivity
      nlinarith
  exact mul_le_mul_of_nonneg_right b g0.le

omit hK in
lemma hG_le : ‖hG K t‖ ≤ 8 * pM K t := by
  rw [hG, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (gG_pos K t)]
  have h := psi0_le t
  have g0 := gG_pos K t
  unfold pM
  have : t ^ 2 + 8 ≤ 8 * (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
  nlinarith

lemma hG1_le : ‖hG1 K t‖ ≤ 148 * pM K t := by
  rw [hG1, Complex.norm_real, Real.norm_eq_abs]
  have g0 := gG_pos K t
  have a := abs_add_le (qD1 rQ0 rQ1 t * gG K t) (qD0 rQ0 t * gG1 K t)
  rw [abs_mul, abs_mul, abs_of_pos g0] at a
  have p0 := psi0_le t
  have p1 := psi1_le t
  have q1 := gG1_le_p hK t
  have ht := abs_nonneg t
  have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have h2 : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
  have b1 : |qD1 rQ0 rQ1 t| * gG K t ≤ 132 * (1 + t ^ 2) ^ 2 * gG K t := by
    apply mul_le_mul_of_nonneg_right _ g0.le; nlinarith
  have b2 : |qD0 rQ0 t| * |gG1 K t| ≤ (t ^ 2 + 8) * (2 * (1 + t ^ 2) * gG K t) :=
    mul_le_mul p0 q1 (abs_nonneg _) (by positivity)
  have b3 : (t ^ 2 + 8) * (2 * (1 + t ^ 2) * gG K t) ≤ 16 * (1 + t ^ 2) ^ 2 * gG K t := by
    have : (t ^ 2 + 8) * (2 * (1 + t ^ 2)) ≤ 16 * (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
    nlinarith
  unfold pM; nlinarith

lemma hG2_le : ‖hG2 K t‖ ≤ 1660 * pM K t := by
  rw [hG2, Complex.norm_real, Real.norm_eq_abs]
  have g0 := gG_pos K t
  have a := abs_add_three (qD2 rQ0 rQ1 rQ2 t * gG K t) (2 * (qD1 rQ0 rQ1 t * gG1 K t))
    (qD0 rQ0 t * gG2 K t)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos g0, abs_two] at a
  have p0 := psi0_le t
  have p1 := psi1_le t
  have p2 := psi2_le t
  have q1 := gG1_le_p hK t
  have q2 := gG2_le_p hK t
  have ht := abs_nonneg t
  have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have h2 : 1 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
  have b1 : |qD2 rQ0 rQ1 rQ2 t| * gG K t ≤ 1100 * (1 + t ^ 2) ^ 2 * gG K t := by
    apply mul_le_mul_of_nonneg_right _ g0.le; nlinarith
  have b2 : |qD1 rQ0 rQ1 t| * |gG1 K t| ≤ (132 * (1 + t ^ 2)) * (2 * (1 + t ^ 2) * gG K t) :=
    mul_le_mul (by nlinarith) q1 (abs_nonneg _) (by positivity)
  have b3 : |qD0 rQ0 t| * |gG2 K t| ≤ (8 * (1 + t ^ 2)) * (4 * (1 + t ^ 2) * gG K t) :=
    mul_le_mul (by nlinarith) q2 (abs_nonneg _) (by positivity)
  unfold pM; nlinarith

lemma hG3_le : ‖hG3 K t‖ ≤ 14000 * (1 + t ^ 2)⁻¹ + 8600 * (gMaj (t / K) / K) := by
  rw [hG3, Complex.norm_real, Real.norm_eq_abs]
  have g0 := gG_pos K t
  have a1 := abs_add_three (qD3 rQ0 rQ1 rQ2 rQ3 t * gG K t) (3 * (qD2 rQ0 rQ1 rQ2 t * gG1 K t))
    (3 * (qD1 rQ0 rQ1 t * gG2 K t))
  have a2 := abs_add_le (qD3 rQ0 rQ1 rQ2 rQ3 t * gG K t + 3 * (qD2 rQ0 rQ1 rQ2 t * gG1 K t) +
    3 * (qD1 rQ0 rQ1 t * gG2 K t)) (qD0 rQ0 t * gG3 K t)
  simp only [abs_mul, abs_of_pos g0, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at a1 a2
  have b1 : |qD3 rQ0 rQ1 rQ2 rQ3 t| * gG K t ≤ 14000 * (1 + t ^ 2)⁻¹ := by
    have := mul_le_mul (psi3_le t) (gG_le_one K t) g0.le (by positivity)
    rw [div_eq_mul_inv] at this; linarith
  have b2 : |qD2 rQ0 rQ1 rQ2 t| * |gG1 K t| ≤ 1100 * (2 * (gMaj (t / K) / K)) :=
    mul_le_mul (psi2_le t) (gG1_wt hK t) (abs_nonneg _) (by norm_num)
  have b3 : |qD1 rQ0 rQ1 t| * |gG2 K t| ≤ 600 * (gMaj (t / K) / K) := by
    have := mul_le_mul_of_nonneg_right (psi1_le t) (abs_nonneg (gG2 K t))
    linarith [gG2_wt hK t]
  have b4 : |qD0 rQ0 t| * |gG3 K t| ≤ 200 * (gMaj (t / K) / K) := by
    have := mul_le_mul_of_nonneg_right (psi0_le t) (abs_nonneg (gG3 K t))
    linarith [gG3_wt hK t]
  linarith

end wt

lemma hint3 {K : ℝ} (hK : 1 ≤ K) : ∀ k ≤ 3, Integrable (deriv^[k] (hG K)) := by
  have hK0 : 0 < K := by linarith
  have hM := integrable_pM hK0.ne'
  intro k hk
  interval_cases k
  · exact (hM.const_mul 8).mono' (continuous_hG K).aestronglyMeasurable
      (ae_of_all _ (fun t => hG_le t))
  · show Integrable (deriv (hG K))
    rw [deriv_hG]
    exact (hM.const_mul 148).mono' (continuous_hG1 K).aestronglyMeasurable
      (ae_of_all _ (hG1_le hK))
  · show Integrable (deriv (deriv (hG K)))
    rw [deriv_hG, deriv_hG1]
    exact (hM.const_mul 1660).mono' (continuous_hG2 K).aestronglyMeasurable
      (ae_of_all _ (hG2_le hK))
  · show Integrable (deriv (deriv (deriv (hG K))))
    rw [deriv_hG, deriv_hG1, deriv_hG2]
    have hm : AEStronglyMeasurable (hG3 K) volume := by
      rw [← deriv_hG2]; exact (measurable_deriv _).aestronglyMeasurable
    exact ((integrable_inv_one_add_sq.const_mul 14000).add
      ((integrable_gMaj_div hK0).const_mul 8600)).mono' hm (ae_of_all _ (hG3_le hK))

lemma deriv3_hG (K : ℝ) : deriv^[3] (hG K) = hG3 K := by
  show deriv (deriv (deriv (hG K))) = _; rw [deriv_hG, deriv_hG1, deriv_hG2]

lemma int_hG3_le {K : ℝ} (hK : 1 ≤ K) : ∫ t, ‖hG3 K t‖ ≤ 14000 * π + 8600 * ∫ s, gMaj s := by
  have hK0 : 0 < K := by linarith
  have i3 : Integrable (hG3 K) := by have := hint3 hK 3 le_rfl; rwa [deriv3_hG] at this
  have ib := (integrable_inv_one_add_sq.const_mul 14000).add
      ((integrable_gMaj_div hK0).const_mul 8600)
  refine (integral_mono i3.norm ib (fun t => hG3_le hK t)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_inv_one_add_sq.const_mul 14000)
      ((integrable_gMaj_div hK0).const_mul 8600), integral_const_mul, integral_const_mul,
    integral_univ_inv_one_add_sq, integral_gMaj_div hK0]

/-- The `K`-free constant `(14000π + 8600 ∫ gMaj) / 4`. -/
noncomputable def hC3 : ℝ := (14000 * π + 8600 * ∫ s, gMaj s) / 4

lemma hC3_nonneg : 0 ≤ hC3 := by
  unfold hC3
  have : 0 ≤ ∫ s, gMaj s := MeasureTheory.integral_nonneg (fun s => gMaj_nonneg s)
  positivity

lemma ksPhi_mul2 (K t : ℝ) : ksPhi K t * t * t = qD0 rQ0 t * gG K t := by
  rw [ksPhi_mul]
  unfold qD0 rP0 rQ0 rw0
  have : t ^ 2 + 4 ≠ 0 := by positivity
  field_simp
  ring

/-- Real form of `H_K`. -/
noncomputable def ksHr (K u : ℝ) : ℝ := ∫ t, ksPhi K t * t * Real.cos (2 * t * u)

/-- `H_K'(u) = ∫ h_K(t) t tanh(πt) (−2t sin(2tu)) dt`. -/
noncomputable def ksH1 (K u : ℝ) : ℝ := ∫ t, ksPhi K t * t * (-(2 * t) * Real.sin (2 * t * u))

lemma ksH_eq_ksHr (K u : ℝ) : ksH K u = (ksHr K u : ℂ) := ksH_eq_ofReal K u

lemma hasDerivAt_ksHr {K : ℝ} (hK : 1 ≤ K) (u : ℝ) : HasDerivAt (ksHr K) (ksH1 K u) u := by
  have hK0 : 0 < K := by linarith
  have iG : Integrable (fun t => ‖hG K t‖) := (hint3 hK 0 (by norm_num)).norm
  have cP := continuous_ksPhi K
  have iF : Integrable (fun t => ‖hF K t‖) := (hint hK 0 (by norm_num)).norm
  have nF : ∀ t, ‖hF K t‖ = |ksPhi K t * t| := by
    intro t; rw [hF, Complex.norm_real, Real.norm_eq_abs, ksPhi_mul]
  have nG : ∀ t, ‖hG K t‖ = |ksPhi K t * t * t| := by
    intro t; rw [hG, Complex.norm_real, Real.norm_eq_abs, ksPhi_mul2]
  have c1 : ∀ x : ℝ, Continuous (fun t => ksPhi K t * t * Real.cos (2 * t * x)) :=
    fun x => (cP.mul continuous_id).mul (by fun_prop)
  have c2 : ∀ x : ℝ, Continuous (fun t => ksPhi K t * t * (-(2 * t) * Real.sin (2 * t * x))) :=
    fun x => (cP.mul continuous_id).mul (by fun_prop)
  have hFi : Integrable (fun t => ksPhi K t * t * Real.cos (2 * t * u)) := by
    refine iF.mono' (c1 u).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [nF, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := u)
    (F := fun u t => ksPhi K t * t * Real.cos (2 * t * u))
    (F' := fun u t => ksPhi K t * t * (-(2 * t) * Real.sin (2 * t * u)))
    (bound := fun t => 2 * ‖hG K t‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun x => (c1 x).aestronglyMeasurable) hFi
    (c2 u).aestronglyMeasurable
    (ae_of_all _ fun t x _ => ?_) (iG.const_mul 2)
    (ae_of_all _ fun t x _ => ?_)
  · exact key.2
  · rw [nG, Real.norm_eq_abs]
    have e : ksPhi K t * t * (-(2 * t) * Real.sin (2 * t * x)) =
        -2 * (ksPhi K t * t * t) * Real.sin (2 * t * x) := by ring
    rw [e, abs_mul, abs_mul, abs_neg, abs_two]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · have := (((hasDerivAt_id x).const_mul (2 * t)).cos).const_mul (ksPhi K t * t)
    refine this.congr_deriv ?_
    simp only [id]; ring
lemma ksH1_im_fourier {K : ℝ} (hK : 1 ≤ K) (u : ℝ) :
    ksH1 K u = 2 * (𝓕 (hG K) (u / π)).im := by
  rw [ksH1, Real.fourier_real_eq]
  have hi : Integrable (fun v : ℝ => 𝐞 (-(v * (u / π))) • hG K v) := by
    have := (fourierIntegral_convergent_iff (μ := volume) (f := hG K) (u / π)).2
      (hint3 hK 0 (by norm_num))
    simpa [real_inner_eq_re_inner, mul_comm] using this
  rw [← RCLike.im_to_complex, ← integral_im hi, ← integral_const_mul]
  congr 1; funext t
  rw [Circle.smul_def, Real.fourierChar_apply, hG, smul_eq_mul, RCLike.im_to_complex,
    Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im, ← ksPhi_mul2]
  have := Real.pi_pos.ne'
  rw [show 2 * π * -(t * (u / π)) = -(2 * t * u) by field_simp, Real.sin_neg]
  ring

/-- **L6'**: `|H_K'(u)| ≤ hC3 / u³` for `u > 0`, uniformly in `K ≥ 1`. -/
theorem ksH1_le {K : ℝ} (hK : 1 ≤ K) {u : ℝ} (hu : 0 < u) : |ksH1 K u| ≤ hC3 / u ^ 3 := by
  have hdiff : ∀ k < 3, Differentiable ℝ (deriv^[k] (hG K)) := by
    intro k hk
    interval_cases k
    · exact fun t => (hasDerivAt_hG K t).differentiableAt
    · show Differentiable ℝ (deriv (hG K))
      rw [deriv_hG]; exact fun t => (hasDerivAt_hG1 K t).differentiableAt
    · show Differentiable ℝ (deriv (deriv (hG K)))
      rw [deriv_hG, deriv_hG1]; exact fun t => (hasDerivAt_hG2 K t).differentiableAt
  have hd := fourier_decay (hG K) 3 (hint3 hK) hdiff (u / π)
  rw [deriv3_hG] at hd
  have hI := int_hG3_le hK
  have hx : 2 * π * |u / π| = 2 * u := by
    rw [abs_div, abs_of_pos hu, abs_of_pos Real.pi_pos]; field_simp
  rw [hx] at hd
  rw [ksH1_im_fourier hK, abs_mul, abs_two]
  have him := Complex.abs_im_le_norm (𝓕 (hG K) (u / π))
  rw [le_div_iff₀ (by positivity)]
  unfold hC3
  have h8 : (2 * u) ^ 3 = 8 * u ^ 3 := by ring
  rw [h8] at hd
  have hu3 : 0 < u ^ 3 := by positivity
  nlinarith

end Goldbach1745928.V7.Spectral.L6
