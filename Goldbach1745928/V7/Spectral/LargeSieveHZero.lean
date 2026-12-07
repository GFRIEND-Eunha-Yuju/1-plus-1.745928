import Goldbach1745928.V7.Spectral.LargeSieveKSDef

/-!
# `∫_0^∞ H_K = 0` and the subtracted Mehler–Sonine formula (owner: spec1)

`∫_0^U H_K(u) du = ½ ∫ h_K(t) tanh(πt) sin(2tU) dt → 0` (Riemann–Lebesgue), hence
`h_K⁺(x) = (4/π²) ∫_0^∞ (cos(x cosh u) − 1) H_K(u) du`.
-/

noncomputable section

open Complex MeasureTheory

namespace Goldbach1745928.V7.Spectral

open Filter Topology

lemma ksKernel_ofReal' (K t : ℝ) :
    ksKernel K t = (((t ^ 2 + 1 / 4) / (t ^ 2 + 4) * Real.exp (-t ^ 2 / K ^ 2) : ℝ) : ℂ) := by
  unfold ksKernel; push_cast; ring_nf

lemma continuous_rtanh' : Continuous Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

/-- `φ(t) = h_K(t) tanh(πt)` as a real function. -/
def ksPhi (K t : ℝ) : ℝ :=
  (t ^ 2 + 1 / 4) / (t ^ 2 + 4) * Real.exp (-t ^ 2 / K ^ 2) * Real.tanh (Real.pi * t)

lemma continuous_ksPhi (K : ℝ) : Continuous (ksPhi K) := by
  unfold ksPhi
  refine Continuous.mul ?_ (continuous_rtanh'.comp (continuous_const.mul continuous_id))
  refine Continuous.mul ?_ (by fun_prop)
  exact (by fun_prop : Continuous fun t : ℝ => t ^ 2 + 1 / 4).div (by fun_prop)
    (fun t => by positivity)

lemma abs_ksPhi_le (K t : ℝ) : |ksPhi K t| ≤ Real.exp (-t ^ 2 / K ^ 2) := by
  unfold ksPhi
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |(t ^ 2 + 1 / 4) / (t ^ 2 + 4)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith
  have h2 : |Real.tanh (Real.pi * t)| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have h3 := Real.exp_pos (-t ^ 2 / K ^ 2)
  calc |(t ^ 2 + 1 / 4) / (t ^ 2 + 4)| * Real.exp (-t ^ 2 / K ^ 2) * |Real.tanh (Real.pi * t)|
      ≤ 1 * Real.exp (-t ^ 2 / K ^ 2) * 1 := by gcongr
    _ = _ := by ring

lemma integrable_gauss' {K : ℝ} (hK : K ≠ 0) :
    Integrable (fun t : ℝ => Real.exp (-t ^ 2 / K ^ 2)) := by
  have hb : 0 < 1 / K ^ 2 := by positivity
  convert integrable_exp_neg_mul_sq hb using 2 with t
  ring_nf

lemma integrable_abs_gauss' {K : ℝ} (hK : K ≠ 0) :
    Integrable (fun t : ℝ => |t| * Real.exp (-t ^ 2 / K ^ 2)) := by
  have hb : 0 < 1 / K ^ 2 := by positivity
  convert (integrable_mul_exp_neg_mul_sq hb).norm using 2 with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  ring_nf

lemma integrable_ksPhi {K : ℝ} (hK : K ≠ 0) : Integrable (ksPhi K) :=
  (integrable_gauss' hK).mono' (continuous_ksPhi K).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact abs_ksPhi_le K t)

/-- Real form of `ksH`. -/
lemma ksH_eq_ofReal (K u : ℝ) :
    ksH K u = ((∫ t : ℝ, ksPhi K t * t * Real.cos (2 * t * u) : ℝ) : ℂ) := by
  unfold ksH
  rw [← integral_complex_ofReal]
  congr 1; funext t
  rw [ksKernel_ofReal']; unfold ksPhi; push_cast; ring

lemma inner_cos_integral (c t U : ℝ) :
    ∫ u in (0 : ℝ)..U, c * t * Real.cos (2 * t * u) = c * Real.sin (2 * t * U) / 2 := by
  rw [intervalIntegral.integral_const_mul]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h2t : (2 * t) ≠ 0 := by positivity
  have := intervalIntegral.integral_comp_mul_left (a := 0) (b := U) Real.cos h2t
  simp only [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at this
  rw [this]
  field_simp

lemma ksH_partial_integral {K : ℝ} (hK : K ≠ 0) {U : ℝ} (hU : 0 ≤ U) :
    ∫ u in (0 : ℝ)..U, (∫ t : ℝ, ksPhi K t * t * Real.cos (2 * t * u)) =
      ∫ t : ℝ, ksPhi K t * Real.sin (2 * t * U) / 2 := by
  have hInt : Integrable (Function.uncurry fun (u t : ℝ) => ksPhi K t * t * Real.cos (2 * t * u))
      ((volume.restrict (Set.Ioc 0 U)).prod volume) := by
    refine ((integrable_abs_gauss' hK).comp_snd (volume.restrict (Set.Ioc 0 U))).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      simp only [Function.uncurry_def]
      exact (((continuous_ksPhi K).comp continuous_snd).mul continuous_snd).mul
        (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).mul continuous_fst))
    · refine Filter.Eventually.of_forall fun p => ?_
      simp only [Function.uncurry_def, Real.norm_eq_abs, abs_mul]
      have h1 := abs_ksPhi_le K p.2
      have h2 := Real.abs_cos_le_one (2 * p.2 * p.1)
      calc |ksPhi K p.2| * |p.2| * |Real.cos (2 * p.2 * p.1)|
          ≤ Real.exp (-p.2 ^ 2 / K ^ 2) * |p.2| * 1 := by gcongr
        _ = _ := by ring
  rw [intervalIntegral.integral_of_le hU, integral_integral_swap hInt]
  congr 1; funext t
  rw [← intervalIntegral.integral_of_le hU, inner_cos_integral]

lemma ksPhi_riemannLebesgue {K : ℝ} (hK : K ≠ 0) :
    Tendsto (fun U : ℝ => ∫ t : ℝ, ksPhi K t * Real.sin (2 * t * U)) atTop (𝓝 0) := by
  have hRL := Real.tendsto_integral_exp_smul_cocompact (fun t => (ksPhi K t : ℂ))
  have hw : Tendsto (fun U : ℝ => -U / Real.pi) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.atBot_div_const Real.pi_pos).mono_right atBot_le_cocompact
  have h := (Complex.continuous_im.tendsto 0).comp (hRL.comp hw)
  simp only [Complex.zero_im] at h
  refine h.congr fun U => ?_
  simp only [Function.comp_apply]
  have hi : Integrable (fun t : ℝ => Real.fourierChar (-(t * (-U / Real.pi))) • (ksPhi K t : ℂ)) := by
    refine (integrable_ksPhi hK).norm.mono' ?_ ?_
    · exact (((Real.continuous_fourierChar.comp (by fun_prop)).smul
        (Complex.continuous_ofReal.comp (continuous_ksPhi K)))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by simp
  have him := integral_im hi
  simp only [RCLike.im_to_complex] at him
  rw [← him]
  congr 1; funext t
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.exp_ofReal_mul_I_im, mul_comm]
  congr 2
  field_simp

theorem ksH_integral_zero (K : ℝ) (hK : 1 ≤ K) (hint : IntegrableOn (ksH K) (Set.Ioi 0)) :
    ∫ u in Set.Ioi (0 : ℝ), ksH K u = 0 := by
  have hK0 : K ≠ 0 := by positivity
  have hlim1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hlim2 : Tendsto (fun U : ℝ => ∫ u in (0 : ℝ)..U, ksH K u) atTop (𝓝 0) := by
    have h0 : Tendsto (fun U : ℝ => (((∫ t : ℝ, ksPhi K t * Real.sin (2 * t * U)) / 2 : ℝ) : ℂ))
        atTop (𝓝 0) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp
        (by simpa using (ksPhi_riemannLebesgue hK0).div_const 2))
      exact this
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with U hU
    simp_rw [ksH_eq_ofReal]
    rw [intervalIntegral.integral_ofReal, ksH_partial_integral hK0 hU, integral_div]
  exact tendsto_nhds_unique hlim1 hlim2

theorem plusTransform_ks {D : SpectralFamily} (hKz : KuznetsovHyp D) (K : ℝ) (hK : 1 ≤ K)
    (htest : KuzTest2 (ksKernel K)) (hint : IntegrableOn (ksH K) (Set.Ioi 0)) (x : ℝ)
    (hx : 0 < x) :
    plusTransform (ksKernel K) x = ((4 / Real.pi ^ 2 : ℝ) : ℂ) *
      ∫ u in Set.Ioi (0 : ℝ), ((Real.cos (x * Real.cosh u) - 1 : ℝ) : ℂ) * ksH K u := by
  have hms := hKz.mehlerSonine (ksKernel K) htest x hx
  have h0 := ksH_integral_zero K hK hint
  have hc : IntegrableOn (fun u : ℝ => (Real.cos (x * Real.cosh u) : ℂ) * ksH K u)
      (Set.Ioi 0) := by
    refine hint.bdd_mul (c := 1) ?_ ?_
    · exact (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun u => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  rw [hms]
  congr 1
  have : (fun u : ℝ => ((Real.cos (x * Real.cosh u) - 1 : ℝ) : ℂ) * ksH K u) =
      fun u => (Real.cos (x * Real.cosh u) : ℂ) * ksH K u - ksH K u := by
    funext u; push_cast; ring
  rw [this, integral_sub hc hint, h0, sub_zero]
  rfl

end Goldbach1745928.V7.Spectral
