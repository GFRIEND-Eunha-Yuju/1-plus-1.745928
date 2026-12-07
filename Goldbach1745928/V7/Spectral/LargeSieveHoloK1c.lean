import Goldbach1745928.V7.Spectral.LargeSieveHoloK1b

/-!
# Holomorphic strong large sieve, K1c: the kernel split, abstract form (owner: yuju)

For `T` with `‖T θ‖ ≤ √(3/θ) L` (`0 < θ ≤ 1`), `T 0 = 0`, `‖T'‖ ≤ D` on `[1/2, 1]` and
`0 < v₀ ≤ 1`:
`‖∫_0^{π/2} g(v) T(cos v) dv‖ ≤ C (L/v₀ + D v₀ + L)`, by
`∫_0^{v₀} g T(cos v) = T(1)∫_0^{v₀} g + ∫_0^{v₀} g (T(cos v) − T(1))`, then `[v₀, 1]`, `[1, π/2]`.
-/

noncomputable section

open Real MeasureTheory Set Finset intervalIntegral

namespace Goldbach1745928.V7.Spectral.HK1

lemma cos_ge_half {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : 1 / 2 ≤ Real.cos v := by
  have := Real.one_sub_sq_div_two_le_cos (x := v)
  nlinarith

section split
variable {K : ℝ} (hK : 1 ≤ K) (n : ℕ) (hn : (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1)
  (T T' : ℝ → ℂ) (hTc : Continuous T) (hd : ∀ θ, HasDerivAt T (T' θ) θ)
  {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
  (hT : ∀ θ, 0 < θ → θ ≤ 1 → ‖T θ‖ ≤ Real.sqrt (3 / θ) * L)
  (hT' : ∀ θ, 1 / 2 ≤ θ → θ ≤ 1 → ‖T' θ‖ ≤ D)
  {v₀ : ℝ} (hv0 : 0 < v₀) (hv1 : v₀ ≤ 1)

local notation "gK" => holoG (holoS n) (holoWt K)

include hTc in
lemma ii_gT (a b : ℝ) : IntervalIntegrable (fun v => ((gK v : ℝ) : ℂ) * T (Real.cos v)) volume a b :=
  ((Complex.continuous_ofReal.comp (holoG_cont _ _)).mul
    (hTc.comp Real.continuous_cos)).intervalIntegrable a b

include hK hT hL hv0 hv1 in
lemma piece_a : ‖T 1 * ((∫ v in (0 : ℝ)..v₀, gK v : ℝ) : ℂ)‖ ≤
    Real.sqrt 3 * L * (Real.exp 1 ^ 2 * (π / 2)) / v₀ := by
  have h1 := hT 1 one_pos le_rfl
  rw [div_one] at h1
  have h2 := int_g_le hK n hv0 (hv1.trans (by linarith [Real.pi_gt_three]))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖T 1‖ * |∫ v in (0 : ℝ)..v₀, gK v| ≤ (Real.sqrt 3 * L) * (Real.exp 1 ^ 2 * (π / 2) / v₀) := by
        gcongr
    _ = _ := by ring

include hK hn hd hT' hD hv0 hv1 in
lemma piece_b : ‖∫ v in (0 : ℝ)..v₀, ((gK v : ℝ) : ℂ) * (T (Real.cos v) - T 1)‖ ≤
    2 * Real.exp 1 ^ 3 * D * v₀ := by
  have hpt : ∀ v ∈ Set.uIoc (0 : ℝ) v₀, ‖((gK v : ℝ) : ℂ) * (T (Real.cos v) - T 1)‖ ≤
      2 * Real.exp 1 ^ 3 * D := by
    intro v hv
    rw [uIoc_of_le hv0.le] at hv
    have hv' : v ≤ 1 := hv.2.trans hv1
    have hc := cos_ge_half hv.1.le hv'
    have hc1 := Real.cos_le_one v
    have mvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := T) (a := Real.cos v) (b := 1)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => hT' x (hc.trans hx.1) hx.2.le) 1 ⟨hc1, le_rfl⟩
    have hs := one_sub_cos_le_sin_sq hv.1.le (hv'.trans (by linarith [Real.pi_gt_three]))
    have hg := g_sin_sq_le hK n hn v
    have hga := abs_nonneg (gK v)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← norm_neg, neg_sub]
    calc |gK v| * ‖T 1 - T (Real.cos v)‖ ≤ |gK v| * (D * (1 - Real.cos v)) := by gcongr
      _ ≤ |gK v| * (D * Real.sin v ^ 2) := by gcongr
      _ = D * (|gK v| * Real.sin v ^ 2) := by ring
      _ ≤ D * (2 * Real.exp 1 ^ 3) := by gcongr
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le_const hpt).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos hv0]

include hK hn hT hL hv0 hv1 in
lemma piece_c1 : ‖∫ v in v₀..1, ((gK v : ℝ) : ℂ) * T (Real.cos v)‖ ≤
    2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 * Real.sqrt 6 * L / v₀ := by
  set A := 2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 * Real.sqrt 6 * L with hA
  have hA0 : 0 ≤ A := by positivity
  have h0 : (0 : ℝ) ∉ Set.uIcc v₀ 1 := by
    rw [Set.uIcc_of_le hv1]; exact fun h => absurd h.1 (not_le.mpr hv0)
  have hpt : ∀ᵐ v ∂volume, v ∈ Set.Ioc v₀ 1 →
      ‖((gK v : ℝ) : ℂ) * T (Real.cos v)‖ ≤ A * v ^ (-2 : ℤ) := by
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hvp : 0 < v := hv0.trans hv.1
    have hc := cos_ge_half hvp.le hv.2
    have hg := g_le_inv_sq hK n hn hvp (hv.2.trans (by linarith [Real.pi_gt_three]))
    have hTv := hT (Real.cos v) (by linarith) (Real.cos_le_one v)
    have hs : Real.sqrt (3 / Real.cos v) ≤ Real.sqrt 6 := Real.sqrt_le_sqrt (by
      rw [div_le_iff₀ (by linarith)]; linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, zpow_neg, zpow_ofNat]
    calc |gK v| * ‖T (Real.cos v)‖ ≤ (2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 / v ^ 2) *
          (Real.sqrt 6 * L) := by
          gcongr
          exact hTv.trans (by gcongr)
      _ = _ := by rw [hA]; field_simp
  have hii : IntervalIntegrable (fun v : ℝ => A * v ^ (-2 : ℤ)) volume v₀ 1 :=
    (intervalIntegrable_zpow (Or.inr h0)).const_mul A
  refine (norm_integral_le_of_norm_le hv1 hpt hii).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  have e : ((1 : ℝ) ^ (-2 + 1 : ℤ) - v₀ ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) = 1 / v₀ - 1 := by
    norm_num; ring
  rw [e]
  calc A * (1 / v₀ - 1) ≤ A * (1 / v₀) := by gcongr; linarith
    _ = A / v₀ := by ring

lemma sqrt_three_div_cos_le {v : ℝ} (h1 : 0 ≤ v) (h2 : v < π / 2) :
    Real.sqrt (3 / Real.cos v) ≤ Real.sqrt (3 * π / 2) * (π / 2 - v) ^ (-(1 / 2) : ℝ) := by
  have hpi := Real.pi_pos
  have hw : 0 < π / 2 - v := by linarith
  have hj : 2 / π * (π / 2 - v) ≤ Real.cos v := by
    rw [← Real.sin_pi_div_two_sub]; exact mul_le_sin hw.le (by linarith)
  have hj0 : 0 < 2 / π * (π / 2 - v) := by positivity
  rw [Real.rpow_neg hw.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc 3 / Real.cos v ≤ 3 / (2 / π * (π / 2 - v)) := by gcongr
    _ = 3 * π / 2 * (π / 2 - v)⁻¹ := by field_simp

include hK hn hT hL in
lemma piece_c2 (hT0 : T 0 = 0) : ‖∫ v in (1 : ℝ)..(π / 2), ((gK v : ℝ) : ℂ) * T (Real.cos v)‖ ≤
    2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 * Real.sqrt (3 * π / 2) * L * 2 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  set A := 2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 * Real.sqrt (3 * π / 2) * L with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ᵐ v ∂volume, v ∈ Set.Ioc 1 (π / 2) →
      ‖((gK v : ℝ) : ℂ) * T (Real.cos v)‖ ≤ A * (π / 2 - v) ^ (-(1 / 2) : ℝ) := by
    refine Filter.Eventually.of_forall fun v hv => ?_
    rcases eq_or_lt_of_le hv.2 with h | h
    · rw [h, Real.cos_pi_div_two, hT0, mul_zero, norm_zero]
      exact mul_nonneg hA0 (Real.rpow_nonneg (by linarith) _)
    · have hvp : 0 < v := by linarith [hv.1]
      have hg := g_le_inv_sq hK n hn hvp hv.2
      have hg' : |gK v| ≤ 2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 := by
        refine hg.trans (div_le_self (by positivity) ?_)
        nlinarith [hv.1]
      have hcos : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
      have hTv := hT (Real.cos v) hcos (Real.cos_le_one v)
      have hs := sqrt_three_div_cos_le hvp.le h
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hr0 : 0 ≤ (π / 2 - v) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
      calc |gK v| * ‖T (Real.cos v)‖ ≤ (2 * Real.exp 1 ^ 3 * (π / 2) ^ 2) *
            ((Real.sqrt (3 * π / 2) * (π / 2 - v) ^ (-(1 / 2) : ℝ)) * L) := by
            gcongr
            exact hTv.trans (by gcongr)
        _ = _ := by rw [hA]; ring
  have hii0 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume (π / 2 - 1) 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hii1 : IntervalIntegrable (fun v : ℝ => (π / 2 - v) ^ (-(1 / 2) : ℝ)) volume 1 (π / 2) := by
    have := hii0.comp_sub_left (π / 2)
    simpa using this
  have hii : IntervalIntegrable (fun v : ℝ => A * (π / 2 - v) ^ (-(1 / 2) : ℝ)) volume 1 (π / 2) :=
    hii1.const_mul A
  refine (norm_integral_le_of_norm_le (by linarith) hpt hii).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
    (fun x => x ^ (-(1 / 2) : ℝ)), sub_self, integral_rpow (Or.inl (by norm_num))]
  have e : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  rw [e, Real.zero_rpow (by norm_num), sub_zero]
  gcongr
  have h1 : (π / 2 - 1) ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  rw [div_le_iff₀ (by norm_num)]; linarith

include hK hn hTc hd hL hD hT hT' hv0 hv1 in
/-- **The kernel split.** -/
theorem kernel_split (hT0 : T 0 = 0) :
    ‖∫ v in (0 : ℝ)..(π / 2), ((gK v : ℝ) : ℂ) * T (Real.cos v)‖ ≤
      (Real.sqrt 3 * Real.exp 1 ^ 2 * (π / 2) + 2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 * Real.sqrt 6) *
          L / v₀ + 2 * Real.exp 1 ^ 3 * D * v₀ +
        2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 * Real.sqrt (3 * π / 2) * L * 2 := by
  have e1 := intervalIntegral.integral_add_adjacent_intervals (ii_gT (K := K) n T hTc 0 v₀) (ii_gT (K := K) n T hTc v₀ 1)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (ii_gT (K := K) n T hTc 0 1)
    (ii_gT (K := K) n T hTc 1 (π / 2))
  have hc1 : Continuous fun v => ((gK v : ℝ) : ℂ) * T 1 :=
    (Complex.continuous_ofReal.comp (holoG_cont _ _)).mul continuous_const
  have hc2 : Continuous fun v => ((gK v : ℝ) : ℂ) * (T (Real.cos v) - T 1) :=
    (Complex.continuous_ofReal.comp (holoG_cont _ _)).mul
      ((hTc.comp Real.continuous_cos).sub continuous_const)
  have e3 : ∫ v in (0 : ℝ)..v₀, ((gK v : ℝ) : ℂ) * T (Real.cos v) =
      T 1 * ((∫ v in (0 : ℝ)..v₀, gK v : ℝ) : ℂ) +
        ∫ v in (0 : ℝ)..v₀, ((gK v : ℝ) : ℂ) * (T (Real.cos v) - T 1) := by
    have e4 : T 1 * ((∫ v in (0 : ℝ)..v₀, gK v : ℝ) : ℂ) =
        ∫ v in (0 : ℝ)..v₀, ((gK v : ℝ) : ℂ) * T 1 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]; ring
    rw [e4, ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  rw [← e2, ← e1, e3]
  have ha := piece_a hK n T hL hT hv0 hv1
  have hb := piece_b hK n hn T T' hd hD hT' hv0 hv1
  have hc := piece_c1 hK n hn T hL hT hv0 hv1
  have hd2 := piece_c2 hK n hn T hL hT hT0
  calc _ ≤ ‖T 1 * ((∫ v in (0 : ℝ)..v₀, gK v : ℝ) : ℂ)‖ +
        ‖∫ v in (0 : ℝ)..v₀, ((gK v : ℝ) : ℂ) * (T (Real.cos v) - T 1)‖ +
        ‖∫ v in v₀..1, ((gK v : ℝ) : ℂ) * T (Real.cos v)‖ +
        ‖∫ v in (1 : ℝ)..(π / 2), ((gK v : ℝ) : ℂ) * T (Real.cos v)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ _ := by
        have : (Real.sqrt 3 * Real.exp 1 ^ 2 * (π / 2) + 2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 *
            Real.sqrt 6) * L / v₀ = Real.sqrt 3 * L * (Real.exp 1 ^ 2 * (π / 2)) / v₀ +
            2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 * Real.sqrt 6 * L / v₀ := by ring
        linarith

end split

end Goldbach1745928.V7.Spectral.HK1
