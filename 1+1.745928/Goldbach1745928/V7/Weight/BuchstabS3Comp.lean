import Goldbach1745928.V7.Weight.BuchstabS3CompData
import Goldbach1745928.V7.Weight.BuchstabS3Red

/-! # The `S₃` component: `U(single [α, d₀), α, T) ≤ 9.6993` (eunha2)

On `[1/10, d₀)` the cell chain of `CertSingle` (data `BuchstabS3CompData`, `c = d = 1/2`);
on `[α, 1/10)` the residual `s ≥ 5` and `𝓕(s) ≤ 𝓕(5) = H(5)/5` (monotone). -/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set

theorem certS3c_check : certSingleCheck certS3cG (1 / 2) (1 / 2) certS3cHead.1 certS3cHead.2.1
    certS3cHead.2.2 certS3cN (25 / 128) (83824 / 10000) = true := by
  decide +kernel

theorem certSingleCap_s3 {u : ℝ} (h1 : 9 / 100 ≤ u) (h2 : u < 25 / 128) :
    certSingleCap u - u = 1 / 2 - 1 / 2 * u := by
  have hv : capV1 u = (1 + u) / 2 := by
    unfold capV1
    exact le_antisymm (min_le_of_left_le (min_le_left _ _))
      (le_min (le_min le_rfl (by linarith)) (by linarith))
  have hm : max (capV1 u) (1 / 2) = (1 + u) / 2 := by rw [hv, max_eq_left]; linarith
  unfold certSingleCap
  rw [hm, if_pos (by linarith)]
  ring

theorem s3_piece_low :
    ∫ u in (9 / 100 : ℝ)..(1 / 10), profileUpper ((1 / 2 - 1 / 2 * u) / (9 / 100)) / (9 / 100 * u) ≤
      certH 5 / 5 / (9 / 100) * (105361 / 1000000) := by
  have hle : (9 / 100 : ℝ) ≤ 1 / 10 := by norm_num
  have hmono : ∀ u ∈ Icc (9 / 100 : ℝ) (1 / 10),
      profileUpper ((1 / 2 - 1 / 2 * u) / (9 / 100)) / (9 / 100 * u) ≤
        (certH 5 / 5 / (9 / 100)) * u⁻¹ := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have h5 : (5 : ℝ) ≤ (1 / 2 - 1 / 2 * u) / (9 / 100) := by
      rw [le_div_iff₀ (by norm_num)]; linarith [hu.2]
    have ha := pU_anti h5
    rw [pU_eq (by linarith), pU_eq (by norm_num)] at ha
    have e : certH 5 / 5 = profileUpper 5 := by unfold certH; ring
    rw [e]
    calc profileUpper ((1 / 2 - 1 / 2 * u) / (9 / 100)) / (9 / 100 * u)
        ≤ profileUpper 5 / (9 / 100 * u) := div_le_div_of_nonneg_right ha (by positivity)
      _ = profileUpper 5 / (9 / 100) * u⁻¹ := by field_simp
  have hi1 := cert_single_integrable (c := 1 / 2) (d := 1 / 2) (by norm_num) (by norm_num) hle
    (by norm_num)
  have hi2 : IntervalIntegrable (fun u : ℝ => (certH 5 / 5 / (9 / 100)) * u⁻¹) volume
      (9 / 100) (1 / 10) :=
    (intervalIntegral.intervalIntegrable_inv (fun x hx h => by
      rw [uIcc_of_le hle] at hx; simp only [id] at h; linarith [hx.1]) continuousOn_id).const_mul _
  refine (intervalIntegral.integral_mono_on hle hi1 hi2 hmono).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) (by norm_num)]
  have hH : 0 ≤ certH 5 := cert_certH_nonneg (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hl := cert_log_le (y := (1 / 10) / (9 / 100)) (l := 105361 / 1000000) (by norm_num)
    (by norm_num) 16 (by
      have hq : (10 / 9 : ℚ) ≤ certExpP (105361 / 1000000 : ℚ) 16 := by decide +kernel
      have hr : ((10 / 9 : ℚ) : ℝ) ≤ ((certExpP (105361 / 1000000 : ℚ) 16 : ℚ) : ℝ) := by
        exact_mod_cast hq
      rw [certExpP_cast] at hr
      norm_num at hr ⊢
      exact hr)
  exact hl

theorem cert_s3_comp : upperDensity (singleDomain α3 d03) (constCut α3) (fun t => singleCap (t 0)) ≤
    96993 / 10000 := by
  change upperDensity (certSingleDomain (9 / 100) (25 / 128)) (certConstCut (9 / 100))
    (fun t => certSingleCap (t 0)) ≤ _
  rw [cert_upperDensity_single (9 / 100) (25 / 128) (1 / 2) (1 / 2) (by norm_num)
    (fun u hu => certSingleCap_s3 hu.1 hu.2)]
  have hc := certS3c_check
  have h := certSingleCheck_sound hc
  simp only [certSingleCheck, Bool.and_eq_true] at hc
  have hH := certNodeOk_sound hc.1.1.1 hc.1.1.2
  simp only [certS3cHead] at h hH
  norm_num at h hH
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (cert_single_integrable (c := 1 / 2) (d := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num : (9 / 100 : ℝ) ≤ 1 / 10) (by norm_num))
    (cert_single_integrable (c := 1 / 2) (d := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num : (1 / 10 : ℝ) ≤ 25 / 128) (by norm_num))
  rw [← hsplit]
  have hl := s3_piece_low
  norm_num at hl h ⊢
  nlinarith [hl, h, hH]

end Goldbach1745928.V7.Weight
