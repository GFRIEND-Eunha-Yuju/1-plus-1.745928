import Goldbach1745928.V7.Weight.TransferDraft
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Explicit profile facts for the V7 §5 numerical certificates

* `profileUpper s = 1/s` for `0 < s ≤ 3`;
* `profileLower x = log (x-1) / x` for `2 ≤ x ≤ 4`;
* `certH s := s · profileUpper s` equals `1 + ∫₂^{s-1} profileLower` on `[3,5]` and is convex
  on `[2,5]`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem cert_E_pos : 0 < 2 * Real.exp Real.eulerMascheroniConstant := by positivity

theorem cert_profileUpper_of_le_three {s : ℝ} (hs : s ≤ 3) : profileUpper s = 1 / s := by
  unfold profileUpper
  rw [jr1965F_eq_of_le_three hs, div_right_comm, div_self cert_E_pos.ne']

theorem cert_jr1965f_eq {x : ℝ} (h2 : 2 ≤ x) (h4 : x ≤ 4) :
    jr1965f x = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (x - 1) / x := by
  have h := jr1965f_integral_recurrence le_rfl h2
  rw [jr1965f_initial le_rfl, mul_zero, zero_add] at h
  have hcongr : ∫ t in (2:ℝ)..x, jr1965F (t - 1) =
      ∫ t in (2:ℝ)..x, 2 * Real.exp Real.eulerMascheroniConstant * (t - 1)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h2] at ht
    simp only
    rw [jr1965F_eq_of_le_three (by linarith [ht.2]), div_eq_mul_inv]
  have hsub := intervalIntegral.integral_comp_sub_right (fun t : ℝ => t⁻¹) (a := 2) (b := x) 1
  rw [hcongr, intervalIntegral.integral_const_mul, hsub,
    integral_inv_of_pos (by norm_num) (by linarith)] at h
  norm_num at h
  rw [eq_div_iff (by linarith), mul_comm]
  exact h

theorem cert_profileLower_eq {x : ℝ} (h2 : 2 ≤ x) (h4 : x ≤ 4) :
    profileLower x = Real.log (x - 1) / x := by
  unfold profileLower
  rw [cert_jr1965f_eq h2 h4, mul_div_assoc, mul_div_cancel_left₀ _ cert_E_pos.ne']

theorem cert_profileLower_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ profileLower x :=
  div_nonneg (jr1965f_nonneg hx) cert_E_pos.le

theorem cert_profileLower_of_le_two {x : ℝ} (hx : x ≤ 2) : profileLower x = 0 := by
  unfold profileLower; rw [jr1965f_initial hx, zero_div]

theorem cert_continuousOn_profileLower : ContinuousOn profileLower (Ioi 0) :=
  continuousOn_jr1965f.div_const _

theorem cert_continuousOn_profileUpper : ContinuousOn profileUpper (Ioi 0) :=
  continuousOn_jr1965F.div_const _

theorem cert_log_three_lt : Real.log 3 < 4 / 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.quadratic_le_exp_of_nonneg (x := 4 / 3) (by norm_num)
  linarith

/-- `log (x-1)/x` is nondecreasing on `[2,4]`. -/
theorem cert_monotoneOn_logRatio :
    MonotoneOn (fun x : ℝ => Real.log (x - 1) / x) (Icc 2 4) := by
  have hd : ∀ x ∈ Ioo (2:ℝ) 4, HasDerivAt (fun x : ℝ => Real.log (x - 1) / x)
      (((1 / (x - 1)) * x - Real.log (x - 1) * 1) / x ^ 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (x - 1)) x := by
      have := ((hasDerivAt_id x).sub_const 1).log (by simp; linarith [hx.1])
      simpa using this
    exact h1.div (hasDerivAt_id x) (by simp; linarith [hx.1])
  apply monotoneOn_of_deriv_nonneg (convex_Icc 2 4)
  · refine ContinuousOn.div ?_ continuousOn_id fun x hx => ?_
    · exact Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const)
        fun x hx => by simp; linarith [hx.1]
    · simp; linarith [hx.1]
  · rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(hd x hx).deriv]
    have hx1 : 0 < x - 1 := by linarith [hx.1]
    have hlog : Real.log (x - 1) ≤ Real.log 3 :=
      Real.log_le_log hx1 (by linarith [hx.2])
    have hq : 4 / 3 ≤ 1 / (x - 1) * x := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hx1]; linarith [hx.2]
    apply div_nonneg _ (by positivity)
    linarith [cert_log_three_lt]

theorem cert_profileLower_mono {x y : ℝ} (_hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 4) :
    profileLower x ≤ profileLower y := by
  rcases le_or_gt y 2 with hy2 | hy2
  · rw [cert_profileLower_of_le_two hy2, cert_profileLower_of_le_two (hxy.trans hy2)]
  rcases le_or_gt x 2 with hx2 | hx2
  · rw [cert_profileLower_of_le_two hx2]; exact cert_profileLower_nonneg (by linarith)
  rw [cert_profileLower_eq hx2.le (hxy.trans hy), cert_profileLower_eq hy2.le hy]
  exact cert_monotoneOn_logRatio ⟨hx2.le, hxy.trans hy⟩ ⟨hy2.le, hy⟩ hxy

/-! ## `H(s) = s 𝓕(s)` -/

/-- `H(s) = s · 𝓕(s)`. -/
noncomputable def certH (s : ℝ) : ℝ := s * profileUpper s

theorem cert_certH_of_le_three {s : ℝ} (h0 : 0 < s) (hs : s ≤ 3) : certH s = 1 := by
  unfold certH; rw [cert_profileUpper_of_le_three hs]; field_simp

theorem cert_hasDerivAt_certH {s : ℝ} (hs : 2 < s) :
    HasDerivAt certH (profileLower (s - 1)) s := by
  have h := (hasDerivAt_mul_jr1965F hs).div_const (2 * Real.exp Real.eulerMascheroniConstant)
  have he : certH = fun x => x * jr1965F x / (2 * Real.exp Real.eulerMascheroniConstant) := by
    funext x; unfold certH profileUpper; rw [mul_div_assoc]
  rw [he]; exact h

theorem cert_certH_eq {s : ℝ} (h3 : 3 ≤ s) (_h5 : s ≤ 5) :
    certH s = 1 + ∫ x in (2:ℝ)..(s - 1), profileLower x := by
  have h := jr1965F_integral_recurrence (by norm_num : (2:ℝ) ≤ 3) h3
  rw [jr1965F_eq_of_le_three le_rfl] at h
  have hsub := intervalIntegral.integral_comp_sub_right (fun t : ℝ => jr1965f t) (a := 3) (b := s) 1
  rw [hsub] at h
  norm_num at h
  unfold certH profileUpper
  unfold profileLower
  rw [intervalIntegral.integral_div, ← mul_div_assoc, h, add_div]
  congr 1
  field_simp

theorem cert_convexOn_certH : ConvexOn ℝ (Icc 2 5) certH := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 2 5)
  · have : ContinuousOn profileUpper (Icc 2 5) :=
      cert_continuousOn_profileUpper.mono fun x hx => by simp; linarith [hx.1]
    exact continuousOn_id.mul this
  · rw [interior_Icc]
    exact fun x hx => (cert_hasDerivAt_certH hx.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(cert_hasDerivAt_certH hx.1).deriv, (cert_hasDerivAt_certH hy.1).deriv]
    exact cert_profileLower_mono (by linarith [hx.1]) (by linarith) (by linarith [hy.2])

theorem cert_certH_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ certH s :=
  mul_nonneg hs.le (div_nonneg (jr1965F_pos hs).le cert_E_pos.le)

end Goldbach1745928.V7.Weight
