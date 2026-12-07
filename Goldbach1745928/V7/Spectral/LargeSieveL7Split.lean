import Goldbach1745928.V7.Spectral.LargeSieveHBound3
import Goldbach1745928.V7.Spectral.LargeSieveFubini

/-!
# L7a: scalar splitting of the Mehler–Sonine integral (spec1)

For `x > 0`, `u₀ > 0` (`H = ksHr K`, `R = (H / sinh)'`):
`∫_0^∞ cos(x cosh u) H = ∫_0^{u₀} (cos(x cosh u) − cos x) H − cos x ∫_{u₀}^∞ H
   − H(u₀)/sinh u₀ · sin(x cosh u₀)/x − ∫_{u₀}^∞ R(u) sin(x cosh u)/x du`.
-/

open Real MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Spectral.L7

open L6

variable {K : ℝ}

lemma ksHr_integrableOn (hK : 1 ≤ K) : IntegrableOn (ksHr K) (Ioi 0) := by
  have h := (ksH_integrableOn K hK).re
  refine h.congr (ae_of_all _ fun u => ?_)
  simp [ksH_eq_ksHr]

lemma ksHr_integral_zero (hK : 1 ≤ K) : ∫ u in Ioi (0 : ℝ), ksHr K u = 0 := by
  have h := ksH_integral_zero K hK (ksH_integrableOn K hK)
  simp_rw [ksH_eq_ksHr] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

lemma abs_ksHr_le (hK : 1 ≤ K) {u : ℝ} (hu : 0 < u) : |ksHr K u| ≤ hC / u ^ 2 := by
  have := ksH_le_inv_sq hK hu
  rwa [ksH_eq_ksHr, Complex.norm_real, Real.norm_eq_abs] at this

lemma continuous_ksHr (hK : 1 ≤ K) : Continuous (ksHr K) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_ksHr hK u).continuousAt

lemma deriv_ksHr (hK : 1 ≤ K) : deriv (ksHr K) = ksH1 K :=
  funext fun u => (hasDerivAt_ksHr hK u).deriv

lemma measurable_ksH1 (hK : 1 ≤ K) : Measurable (ksH1 K) := by
  rw [← deriv_ksHr hK]; exact measurable_deriv _

/-- `R = (H / sinh)' = H₁ / sinh − H cosh / sinh²`. -/
noncomputable def ksR (K u : ℝ) : ℝ :=
  ksH1 K u / Real.sinh u - ksHr K u * Real.cosh u / Real.sinh u ^ 2

lemma hasDerivAt_ksHr_div_sinh (hK : 1 ≤ K) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u => ksHr K u / Real.sinh u) (ksR K u) u := by
  have hs : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.2 hu).ne'
  have := (hasDerivAt_ksHr hK u).div (Real.hasDerivAt_sinh u) hs
  refine this.congr_deriv ?_
  unfold ksR; field_simp

lemma rpow_neg_nat {u : ℝ} (hu : 0 < u) (n : ℕ) : u ^ (-(n : ℝ)) = 1 / u ^ n := by
  rw [Real.rpow_neg hu.le, Real.rpow_natCast, one_div]

lemma integrableOn_inv_pow {u₀ : ℝ} (hu₀ : 0 < u₀) {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun u : ℝ => 1 / u ^ n) (Ioi u₀) := by
  have := integrableOn_Ioi_rpow_of_lt (a := -(n : ℝ)) (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith) hu₀
  refine this.congr_fun (fun u hu => ?_) measurableSet_Ioi
  exact rpow_neg_nat (hu₀.trans hu) n

lemma cosh_div_sinh_sq_le {u₀ u : ℝ} (hu₀ : 0 < u₀) (hu : u₀ ≤ u) :
    Real.cosh u / Real.sinh u ^ 2 ≤ 1 / Real.sinh u₀ + 1 / Real.sinh u₀ ^ 2 := by
  have s0 : 0 < Real.sinh u₀ := Real.sinh_pos_iff.2 hu₀
  have s1 : Real.sinh u₀ ≤ Real.sinh u := Real.sinh_le_sinh.2 hu
  have s2 : 0 < Real.sinh u := s0.trans_le s1
  have hc : Real.cosh u ≤ Real.sinh u + 1 := by
    have := Real.cosh_sub_sinh u
    have := Real.exp_le_one_iff.2 (by linarith : -u ≤ 0)
    linarith
  calc Real.cosh u / Real.sinh u ^ 2 ≤ (Real.sinh u + 1) / Real.sinh u ^ 2 := by gcongr
    _ = 1 / Real.sinh u + 1 / Real.sinh u ^ 2 := by field_simp
    _ ≤ _ := by gcongr

lemma abs_ksR_le (hK : 1 ≤ K) {u₀ u : ℝ} (hu₀ : 0 < u₀) (hu : u₀ ≤ u) :
    |ksR K u| ≤ hC3 / Real.sinh u₀ * (1 / u ^ 3) +
      hC * (1 / Real.sinh u₀ + 1 / Real.sinh u₀ ^ 2) * (1 / u ^ 2) := by
  have up : 0 < u := hu₀.trans_le hu
  have s0 : 0 < Real.sinh u₀ := Real.sinh_pos_iff.2 hu₀
  have s1 : Real.sinh u₀ ≤ Real.sinh u := Real.sinh_le_sinh.2 hu
  have s2 : 0 < Real.sinh u := s0.trans_le s1
  have c0 : 0 < Real.cosh u := Real.cosh_pos u
  have h1 := ksH1_le hK up
  have h0 := abs_ksHr_le hK up
  have hcs := cosh_div_sinh_sq_le hu₀ hu
  unfold ksR
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos s2]
    calc |ksH1 K u| / Real.sinh u ≤ (hC3 / u ^ 3) / Real.sinh u₀ := by
          gcongr
          exact (abs_nonneg _).trans h1
      _ = _ := by ring
  · rw [abs_div, abs_mul, abs_of_pos c0, abs_of_pos (by positivity : 0 < Real.sinh u ^ 2),
      mul_div_assoc]
    calc |ksHr K u| * (Real.cosh u / Real.sinh u ^ 2)
        ≤ (hC / u ^ 2) * (1 / Real.sinh u₀ + 1 / Real.sinh u₀ ^ 2) := by
          have : 0 ≤ hC / u ^ 2 := (abs_nonneg _).trans h0
          gcongr
      _ = _ := by ring

lemma measurable_ksR (hK : 1 ≤ K) : Measurable (ksR K) := by
  unfold ksR
  have h0 := (continuous_ksHr hK).measurable
  have h1 := measurable_ksH1 hK
  exact (h1.div Real.continuous_sinh.measurable).sub
    ((h0.mul Real.continuous_cosh.measurable).div (Real.continuous_sinh.measurable.pow_const 2))

lemma integrableOn_ksR (hK : 1 ≤ K) {u₀ : ℝ} (hu₀ : 0 < u₀) : IntegrableOn (ksR K) (Ioi u₀) := by
  have i3 := integrableOn_inv_pow hu₀ (n := 3) (by norm_num)
  have i2 := integrableOn_inv_pow hu₀ (n := 2) (by norm_num)
  refine Integrable.mono' ((i3.const_mul (hC3 / Real.sinh u₀)).add
    (i2.const_mul (hC * (1 / Real.sinh u₀ + 1 / Real.sinh u₀ ^ 2))))
    (measurable_ksR hK).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
  rw [Real.norm_eq_abs]
  exact abs_ksR_le hK hu₀ (le_of_lt hu)

lemma tendsto_const_div_sq_atTop (C : ℝ) : Tendsto (fun u : ℝ => C / u ^ 2) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop.const_mul C
  simpa [div_eq_mul_inv] using this

/-- One integration by parts on `(u₀, ∞)`. -/
lemma ibp_tail (hK : 1 ≤ K) {x : ℝ} (hx : 0 < x) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ∫ u in Ioi u₀, Real.cos (x * Real.cosh u) * ksHr K u =
      -(ksHr K u₀ / Real.sinh u₀ * (Real.sin (x * Real.cosh u₀) / x)) -
        ∫ u in Ioi u₀, ksR K u * (Real.sin (x * Real.cosh u) / x) := by
  have s0 : 0 < Real.sinh u₀ := Real.sinh_pos_iff.2 hu₀
  set f : ℝ → ℝ := fun u => ksHr K u / Real.sinh u
  set v : ℝ → ℝ := fun u => Real.sin (x * Real.cosh u) / x
  have hv : ∀ u, HasDerivAt v (Real.cos (x * Real.cosh u) * Real.sinh u) u := by
    intro u
    have := (((Real.hasDerivAt_cosh u).const_mul x).sin).div_const x
    refine this.congr_deriv ?_
    field_simp
  have hf : ∀ u ∈ Ioi u₀, HasDerivAt f (ksR K u) u :=
    fun u hu => hasDerivAt_ksHr_div_sinh hK (hu₀.trans hu)
  have iH : IntegrableOn (ksHr K) (Ioi u₀) :=
    (ksHr_integrableOn hK).mono_set (Ioi_subset_Ioi hu₀.le)
  have eq1 : EqOn (fun u => f u * (Real.cos (x * Real.cosh u) * Real.sinh u))
      (fun u => Real.cos (x * Real.cosh u) * ksHr K u) (Ioi u₀) := by
    intro u hu
    have : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.2 (hu₀.trans hu)).ne'
    simp only [f]; field_simp
  have iC : IntegrableOn (fun u => Real.cos (x * Real.cosh u) * ksHr K u) (Ioi u₀) := by
    refine iH.bdd_mul (c := 1) ?_ ?_
    · exact (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh)).aestronglyMeasurable
    · exact Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have iR : IntegrableOn (fun u => ksR K u * v u) (Ioi u₀) := by
    refine (integrableOn_ksR hK hu₀).mul_bdd (c := 1 / x) ?_ ?_
    · exact ((Real.continuous_sin.comp (continuous_const.mul Real.continuous_cosh)).div_const
        x).aestronglyMeasurable
    · exact Eventually.of_forall fun u => by
        simp only [v, Real.norm_eq_abs, abs_div, abs_of_pos hx]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hx.le
  have h0 : Tendsto (f * v) (𝓝[>] u₀) (𝓝 (f u₀ * v u₀)) := by
    have cf : ContinuousAt f u₀ := (hasDerivAt_ksHr_div_sinh hK hu₀).continuousAt
    have cv : ContinuousAt v u₀ := (hv u₀).continuousAt
    exact (cf.mul cv).tendsto.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (f * v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_sq_atTop (hC / Real.sinh u₀ / x))
    filter_upwards [eventually_gt_atTop u₀] with u hu
    have up : 0 < u := hu₀.trans hu
    have s1 : Real.sinh u₀ ≤ Real.sinh u := Real.sinh_le_sinh.2 hu.le
    have s2 : 0 < Real.sinh u := s0.trans_le s1
    have hH := abs_ksHr_le hK up
    simp only [Pi.mul_apply, f, v, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos s2,
      abs_of_pos hx]
    have hs := Real.abs_sin_le_one (x * Real.cosh u)
    have hHn : 0 ≤ hC / u ^ 2 := (abs_nonneg _).trans hH
    calc |ksHr K u| / Real.sinh u * (|Real.sin (x * Real.cosh u)| / x)
        ≤ (hC / u ^ 2) / Real.sinh u₀ * (1 / x) := by gcongr
      _ = hC / Real.sinh u₀ / x / u ^ 2 := by ring
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hf (fun u _ => hv u)
    (iC.congr_fun eq1.symm measurableSet_Ioi) iR h0 hinf
  rw [setIntegral_congr_fun measurableSet_Ioi eq1] at key
  rw [key]; simp only [f, v]; ring

lemma split_Ioi {f : ℝ → ℝ} {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (hf : IntegrableOn f (Ioi 0)) :
    ∫ u in Ioi (0 : ℝ), f u = (∫ u in (0 : ℝ)..u₀, f u) + ∫ u in Ioi u₀, f u := by
  rw [intervalIntegral.integral_of_le hu₀, ← setIntegral_union (Ioc_disjoint_Ioi_same)
    measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hu₀)),
    Ioc_union_Ioi_eq_Ioi hu₀]

/-- **L7a**: the splitting of `∫_0^∞ cos(x cosh u) H(u) du` at `u₀`. -/
theorem ms_split (hK : 1 ≤ K) {x : ℝ} (hx : 0 < x) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ∫ u in Ioi (0 : ℝ), Real.cos (x * Real.cosh u) * ksHr K u =
      (∫ u in (0 : ℝ)..u₀, (Real.cos (x * Real.cosh u) - Real.cos x) * ksHr K u)
      - Real.cos x * (∫ u in Ioi u₀, ksHr K u)
      - ksHr K u₀ / Real.sinh u₀ * (Real.sin (x * Real.cosh u₀) / x)
      - ∫ u in Ioi u₀, ksR K u * (Real.sin (x * Real.cosh u) / x) := by
  have iH := ksHr_integrableOn hK
  have iC : IntegrableOn (fun u => Real.cos (x * Real.cosh u) * ksHr K u) (Ioi 0) := by
    refine iH.bdd_mul (c := 1) ?_ ?_
    · exact (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh)).aestronglyMeasurable
    · exact Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have z := ksHr_integral_zero hK
  rw [split_Ioi hu₀.le iH] at z
  have s1 := split_Ioi hu₀.le iC
  have s2 := ibp_tail hK hx hu₀
  have cH : Continuous (ksHr K) := continuous_ksHr hK
  have e : ∫ u in (0 : ℝ)..u₀, Real.cos (x * Real.cosh u) * ksHr K u =
      (∫ u in (0 : ℝ)..u₀, (Real.cos (x * Real.cosh u) - Real.cos x) * ksHr K u) +
        Real.cos x * ∫ u in (0 : ℝ)..u₀, ksHr K u := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · congr 1; funext u; ring
    · exact ((((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh)).sub
        continuous_const).mul cH).intervalIntegrable _ _)
    · exact ((continuous_const.mul cH).intervalIntegrable _ _)
  have z' : (∫ u in (0 : ℝ)..u₀, ksHr K u) = -∫ u in Ioi u₀, ksHr K u := by linarith
  rw [z'] at e
  rw [s1, s2, e]
  linarith

end Goldbach1745928.V7.Spectral.L7
