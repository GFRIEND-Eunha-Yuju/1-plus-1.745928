import Goldbach1745928.V7.Spectral.LargeSieveL7Split

/-!
# L7d: `∫_{u₀}^∞ |R(u)| e^{u/2} du ≤ CR / u₀³` for `0 < u₀ ≤ 1`, uniformly in `K ≥ 1` (spec1)

`|R| ≤ (hC3 + 2hC)/u⁴` on `(0, 1]` and `|R| ≤ (4hC3 + 16hC) e^{-u}` on `[1, ∞)`, so
`|R(u)| e^{u/2} ≤ 2(hC3 + 2hC)/u⁴ + 8(4hC3 + 16hC)/u²`.
-/

open Real MeasureTheory Set Filter

namespace Goldbach1745928.V7.Spectral.L7

open L6

variable {K : ℝ}

lemma cosh_one_le_two : Real.cosh 1 ≤ 2 := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  linarith

lemma exp_half_le_two {u : ℝ} (hu : u ≤ 1) : Real.exp (u / 2) ≤ 2 := by
  have : Real.exp (u / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

lemma sinh_ge_exp_div_four {u : ℝ} (hu : 1 ≤ u) : Real.exp u / 4 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-u) ≤ Real.exp u / 2 := by
    have : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    have hx : 2 ≤ Real.exp u := by
      have := Real.add_one_le_exp u; linarith
    nlinarith [Real.exp_pos (-u), Real.exp_pos u]
  linarith

lemma R_small (hK : 1 ≤ K) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |ksR K u| * Real.exp (u / 2) ≤ 2 * (hC3 + 2 * hC) * (1 / u ^ 4) := by
  have s2 : 0 < Real.sinh u := Real.sinh_pos_iff.2 hu0
  have su : u ≤ Real.sinh u := by
    have := Real.self_le_sinh_iff.2 hu0.le; exact this
  have c0 : 0 < Real.cosh u := Real.cosh_pos u
  have c1 : Real.cosh u ≤ 2 := by
    have : Real.cosh u ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh, abs_of_pos hu0, abs_one]; exact hu1
    linarith [cosh_one_le_two]
  have h1 := ksH1_le hK hu0
  have h0 := abs_ksHr_le hK hu0
  have e2 := exp_half_le_two hu1
  have hC0 := hC_nonneg
  have hC30 := hC3_nonneg
  have bR : |ksR K u| ≤ (hC3 + 2 * hC) * (1 / u ^ 4) := by
    unfold ksR
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos s2, abs_div, abs_mul, abs_of_pos c0,
      abs_of_pos (by positivity : 0 < Real.sinh u ^ 2)]
    have a1 : |ksH1 K u| / Real.sinh u ≤ hC3 * (1 / u ^ 4) := by
      rw [div_le_iff₀ s2]
      calc |ksH1 K u| ≤ hC3 / u ^ 3 := h1
        _ = hC3 * (1 / u ^ 4) * u := by field_simp
        _ ≤ hC3 * (1 / u ^ 4) * Real.sinh u := by gcongr
    have a2 : |ksHr K u| * Real.cosh u / Real.sinh u ^ 2 ≤ 2 * hC * (1 / u ^ 4) := by
      rw [div_le_iff₀ (by positivity)]
      have hs2 : u ^ 2 ≤ Real.sinh u ^ 2 := pow_le_pow_left₀ hu0.le su 2
      calc |ksHr K u| * Real.cosh u ≤ (hC / u ^ 2) * 2 := by
            gcongr
        _ = 2 * hC * (1 / u ^ 4) * u ^ 2 := by field_simp
        _ ≤ 2 * hC * (1 / u ^ 4) * Real.sinh u ^ 2 := by gcongr
    linarith
  have : 0 ≤ (hC3 + 2 * hC) * (1 / u ^ 4) := by positivity
  calc |ksR K u| * Real.exp (u / 2) ≤ (hC3 + 2 * hC) * (1 / u ^ 4) * 2 := by
        gcongr
    _ = _ := by ring

lemma exp_neg_half_le {u : ℝ} (hu : 0 < u) : Real.exp (-(u / 2)) ≤ 8 * (1 / u ^ 2) := by
  have h := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ u / 2)
  have hp : u ^ 2 / 8 ≤ Real.exp (u / 2) := by nlinarith
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have : 8 * (1 / u ^ 2) * (u ^ 2 / 8) = 1 := by field_simp
  nlinarith [Real.exp_pos (u / 2), (by positivity : (0 : ℝ) < 8 * (1 / u ^ 2))]

lemma R_large (hK : 1 ≤ K) {u : ℝ} (hu : 1 ≤ u) :
    |ksR K u| * Real.exp (u / 2) ≤ 8 * (4 * hC3 + 16 * hC) * (1 / u ^ 2) := by
  have hu0 : 0 < u := by linarith
  have s4 := sinh_ge_exp_div_four hu
  have E := Real.exp_pos u
  have s2 : 0 < Real.sinh u := lt_of_lt_of_le (by positivity) s4
  have c0 : 0 < Real.cosh u := Real.cosh_pos u
  have cE : Real.cosh u ≤ Real.exp u := by
    rw [Real.cosh_eq]; have := Real.exp_le_exp.2 (by linarith : -u ≤ u); linarith
  have h1 := ksH1_le hK hu0
  have h0 := abs_ksHr_le hK hu0
  have hC0 := hC_nonneg
  have hC30 := hC3_nonneg
  have u3 : 1 ≤ u ^ 3 := one_le_pow₀ hu
  have u2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have h1' : |ksH1 K u| ≤ hC3 := h1.trans (div_le_self hC30 u3)
  have h0' : |ksHr K u| ≤ hC := h0.trans (div_le_self hC0 u2)
  have eEm : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have bR : |ksR K u| ≤ (4 * hC3 + 16 * hC) * Real.exp (-u) := by
    unfold ksR
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos s2, abs_div, abs_mul, abs_of_pos c0,
      abs_of_pos (by positivity : 0 < Real.sinh u ^ 2)]
    have a1 : |ksH1 K u| / Real.sinh u ≤ 4 * hC3 * Real.exp (-u) := by
      rw [div_le_iff₀ s2]
      calc |ksH1 K u| ≤ hC3 := h1'
        _ = 4 * hC3 * Real.exp (-u) * (Real.exp u / 4) := by
            have : hC3 * (Real.exp u * Real.exp (-u)) = hC3 := by rw [eEm, mul_one]
            linarith
        _ ≤ 4 * hC3 * Real.exp (-u) * Real.sinh u := by gcongr
    have a2 : |ksHr K u| * Real.cosh u / Real.sinh u ^ 2 ≤ 16 * hC * Real.exp (-u) := by
      rw [div_le_iff₀ (by positivity)]
      have hs2 : (Real.exp u / 4) ^ 2 ≤ Real.sinh u ^ 2 := pow_le_pow_left₀ (by positivity) s4 2
      calc |ksHr K u| * Real.cosh u ≤ hC * Real.exp u := by gcongr
        _ = 16 * hC * Real.exp (-u) * (Real.exp u / 4) ^ 2 := by
            have : Real.exp u * Real.exp u * Real.exp (-u) = Real.exp u := by
              rw [mul_assoc, eEm, mul_one]
            nlinarith
        _ ≤ 16 * hC * Real.exp (-u) * Real.sinh u ^ 2 := by gcongr
    linarith
  have eh : Real.exp (-u) * Real.exp (u / 2) = Real.exp (-(u / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |ksR K u| * Real.exp (u / 2) ≤ (4 * hC3 + 16 * hC) * Real.exp (-u) * Real.exp (u / 2) := by
        gcongr
    _ = (4 * hC3 + 16 * hC) * Real.exp (-(u / 2)) := by rw [mul_assoc, eh]
    _ ≤ (4 * hC3 + 16 * hC) * (8 * (1 / u ^ 2)) := by gcongr; exact exp_neg_half_le hu0
    _ = _ := by ring

/-- The `K`-free constant of L7d. -/
noncomputable def CR : ℝ := 2 * (hC3 + 2 * hC) + 8 * (4 * hC3 + 16 * hC)

lemma CR_nonneg : 0 ≤ CR := by unfold CR; have := hC_nonneg; have := hC3_nonneg; positivity

lemma integrableOn_R_exp (hK : 1 ≤ K) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    IntegrableOn (fun u => |ksR K u| * Real.exp (u / 2)) (Ioi u₀) := by
  have i4 := integrableOn_inv_pow hu₀ (n := 4) (by norm_num)
  have i2 := integrableOn_inv_pow hu₀ (n := 2) (by norm_num)
  refine Integrable.mono' ((i4.const_mul (2 * (hC3 + 2 * hC))).add
    (i2.const_mul (8 * (4 * hC3 + 16 * hC))))
    (((measurable_ksR hK).abs.mul (Real.continuous_exp.measurable.comp
      (measurable_id.div_const 2))).aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
  have up : 0 < u := hu₀.trans hu
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have a : 0 ≤ 2 * (hC3 + 2 * hC) * (1 / u ^ 4) := by
    have := hC_nonneg; have := hC3_nonneg; positivity
  have b : 0 ≤ 8 * (4 * hC3 + 16 * hC) * (1 / u ^ 2) := by
    have := hC_nonneg; have := hC3_nonneg; positivity
  rcases le_or_gt u 1 with h | h
  · have := R_small hK up h; simp only [Pi.add_apply]; linarith
  · have := R_large hK h.le; simp only [Pi.add_apply]; linarith

/-- **L7d**: `∫_{u₀}^∞ |R(u)| e^{u/2} du ≤ CR / u₀³` for `0 < u₀ ≤ 1`. -/
theorem int_R_le (hK : 1 ≤ K) {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ ≤ 1) :
    ∫ u in Ioi u₀, |ksR K u| * Real.exp (u / 2) ≤ CR / u₀ ^ 3 := by
  have i4 := integrableOn_inv_pow hu₀ (n := 4) (by norm_num)
  have i2 := integrableOn_inv_pow hu₀ (n := 2) (by norm_num)
  have ib := (i4.const_mul (2 * (hC3 + 2 * hC))).add (i2.const_mul (8 * (4 * hC3 + 16 * hC)))
  have hle : ∀ u ∈ Ioi u₀, |ksR K u| * Real.exp (u / 2) ≤
      2 * (hC3 + 2 * hC) * (1 / u ^ 4) + 8 * (4 * hC3 + 16 * hC) * (1 / u ^ 2) := by
    intro u hu
    have up : 0 < u := hu₀.trans hu
    have a : 0 ≤ 2 * (hC3 + 2 * hC) * (1 / u ^ 4) := by
      have := hC_nonneg; have := hC3_nonneg; positivity
    have b : 0 ≤ 8 * (4 * hC3 + 16 * hC) * (1 / u ^ 2) := by
      have := hC_nonneg; have := hC3_nonneg; positivity
    rcases le_or_gt u 1 with h | h
    · have := R_small hK up h; linarith
    · have := R_large hK h.le; linarith
  refine (setIntegral_mono_on (integrableOn_R_exp hK hu₀) ib measurableSet_Ioi hle).trans ?_
  have v4 : ∫ u in Ioi u₀, 1 / u ^ 4 = 1 / (3 * u₀ ^ 3) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi (fun u hu => rpow_neg_nat (hu₀.trans hu) 4),
      integral_Ioi_rpow_of_lt (by norm_num) hu₀]
    rw [show (-((4 : ℕ) : ℝ) + 1) = -(3 : ℕ) by norm_num, rpow_neg_nat hu₀]; push_cast; field_simp
  have v2 : ∫ u in Ioi u₀, 1 / u ^ 2 = 1 / u₀ := by
    rw [← setIntegral_congr_fun measurableSet_Ioi (fun u hu => rpow_neg_nat (hu₀.trans hu) 2),
      integral_Ioi_rpow_of_lt (by norm_num) hu₀]
    rw [show (-((2 : ℕ) : ℝ) + 1) = -(1 : ℕ) by norm_num, rpow_neg_nat hu₀]; push_cast; field_simp
  simp only [Pi.add_apply]
  rw [integral_add (i4.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    v4, v2]
  have hC0 := hC_nonneg
  have hC30 := hC3_nonneg
  have h3 : 1 / (3 * u₀ ^ 3) ≤ 1 / u₀ ^ 3 := by
    gcongr; nlinarith [pow_pos hu₀ 3]
  have h1 : 1 / u₀ ≤ 1 / u₀ ^ 3 := by
    gcongr
    calc u₀ ^ 3 ≤ u₀ ^ 1 := pow_le_pow_of_le_one hu₀.le hu₁ (by norm_num)
      _ = u₀ := pow_one _
  unfold CR
  have A0 : 0 ≤ 2 * (hC3 + 2 * hC) := by positivity
  have B0 : 0 ≤ 8 * (4 * hC3 + 16 * hC) := by positivity
  calc 2 * (hC3 + 2 * hC) * (1 / (3 * u₀ ^ 3)) + 8 * (4 * hC3 + 16 * hC) * (1 / u₀)
      ≤ 2 * (hC3 + 2 * hC) * (1 / u₀ ^ 3) + 8 * (4 * hC3 + 16 * hC) * (1 / u₀ ^ 3) := by
        gcongr
    _ = _ := by ring

end Goldbach1745928.V7.Spectral.L7
