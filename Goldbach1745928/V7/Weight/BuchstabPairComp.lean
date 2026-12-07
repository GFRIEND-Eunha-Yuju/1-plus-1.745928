import Goldbach1745928.V7.Weight.BuchstabPairRed
import Goldbach1745928.V7.Weight.CertPairReduce

/-!
# Pair components `L(pairDomain, α, pairCap)` via cert's pair checker (eunha2)

Variant of `cert_pair_reduce` with an affine LOWER bound `c - d x ≤ pairCap - x` (instead of
equality with `v(x) - x`) and the global monotonicity of `𝒻`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

theorem profileLower_mono_all {x y : ℝ} (h : x ≤ y) : profileLower x ≤ profileLower y := by
  rcases lt_or_ge x 1 with hx | hx
  · rw [cert_profileLower_of_le_two (by linarith)]; exact cert_profileLower_nonneg' y
  · rw [← pL_eq hx, ← pL_eq (hx.trans h)]; exact pL_mono h

theorem pc_reduce {c d a b ys ye : ℝ} {diag : Bool}
    (hab : a ≤ b) (ha : 0 < a) (hys : 0 < ys)
    (htop : ∀ x ∈ Ico a b, ys ≤ certTop diag ye x) {S : Set (Fin 2 → ℝ)}
    (hD : S = (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹' certRegion diag a b ys ye)
    (hv : ∀ z ∈ certRegion diag a b ys ye,
      c - d * z.1 ≤ pairCap ((MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm z) - z.1)
    (hs4 : ∀ z ∈ certRegion diag a b ys ye, (c - d * z.1 - z.2) / (9 / 100) ≤ 4) :
    (∫ x in a..b, certInner c d diag ys ye x) ≤ lowerDensity S (constCut α3) pairCap ∧
      IntervalIntegrable (certInner c d diag ys ye) volume a b := by
  set R := certRegion diag a b ys ye
  set e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hR := measurableSet_certRegion diag a b ys ye
  have he0 : ∀ z : ℝ × ℝ, e.symm z 0 = z.1 := fun z => rfl
  have he1 : ∀ z : ℝ × ℝ, e.symm z 1 = z.2 := fun z => rfl
  have hmem : ∀ z ∈ R, a ≤ z.1 ∧ ys ≤ z.2 := fun z hz => ⟨hz.1, hz.2.2.1⟩
  have hα : α3 = 9 / 100 := rfl
  set g : (Fin 2 → ℝ) → ℝ := fun t =>
    profileLower (residual (constCut α3) pairCap t) / (constCut α3 t * ∏ i, t i)
  set K : ℝ × ℝ → ℝ := fun z => certK c d z.1 z.2
  have hK_meas : Measurable K := by
    have hp := cert_continuous_profileLower.measurable
    simp only [K, certK]
    fun_prop
  have hg_meas : Measurable fun z => g (e.symm z) := by
    have hp := cert_continuous_profileLower.measurable
    have hc : Measurable fun z : ℝ × ℝ => pairCap (e.symm z) :=
      measurable_pairCap.comp e.symm.measurable
    simp only [g, residual, constCut, Fin.sum_univ_two, Fin.prod_univ_two, he0, he1]
    fun_prop
  have hKint : IntegrableOn K R := by
    refine Measure.integrableOn_of_bounded (volume_certRegion_ne_top diag a b ys ye)
      hK_meas.aestronglyMeasurable (M := 4 * (profileLower 4 / (9 / 100 * (a * ys)))) ?_
    filter_upwards [ae_restrict_mem hR] with z hz
    exact certK_le_bound ha hys (hmem z hz).1 (hmem z hz).2 (hs4 z hz)
  have hGint : IntegrableOn (fun z => 4 * g (e.symm z)) R := by
    refine Measure.integrableOn_of_bounded (volume_certRegion_ne_top diag a b ys ye)
      (hg_meas.const_mul 4).aestronglyMeasurable
      (M := 4 * (profC / (9 / 100 * (a * ys)))) ?_
    filter_upwards [ae_restrict_mem hR] with z hz
    have hx0 : 0 < z.1 := lt_of_lt_of_le ha (hmem z hz).1
    have hy0 : 0 < z.2 := lt_of_lt_of_le hys (hmem z hz).2
    have hf := profileLower_abs_le (residual (constCut α3) pairCap (e.symm z))
    have hf0 := cert_profileLower_nonneg' (residual (constCut α3) pairCap (e.symm z))
    have hprod : (constCut α3 (e.symm z) * ∏ i, e.symm z i) = 9 / 100 * (z.1 * z.2) := by
      simp only [constCut, Fin.prod_univ_two, he0, he1, hα]
    simp only [g, hprod]
    rw [abs_of_nonneg hf0] at hf
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc _ ≤ profC / (9 / 100 * (z.1 * z.2)) := by gcongr
      _ ≤ profC / (9 / 100 * (a * ys)) := by
        apply div_le_div_of_nonneg_left (hf0.trans hf) (by positivity)
        have := (hmem z hz).1; have := (hmem z hz).2
        gcongr
  obtain ⟨hiter, hII⟩ := cert_iterated hab htop hKint
  refine ⟨?_, hII⟩
  unfold lowerDensity
  rw [hD]
  have hpres := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun z => g (e.symm z)) R
  have hcongr : (∫ t in e ⁻¹' R, g t) = ∫ t in e ⁻¹' R, g (e.symm (e t)) := by
    congr 1
  rw [hcongr]
  erw [hpres]
  have hinner : (fun x => certInner c d diag ys ye x) =
      fun x => ∫ y in ys..certTop diag ye x, K (x, y) := rfl
  rw [hinner, ← hiter, ← MeasureTheory.integral_const_mul]
  apply setIntegral_mono_on hKint hGint hR
  intro z hz
  have hx0 : 0 < z.1 := lt_of_lt_of_le ha (hmem z hz).1
  have hy0 : 0 < z.2 := lt_of_lt_of_le hys (hmem z hz).2
  simp only [K, g, certK, residual, constCut, Fin.sum_univ_two, Fin.prod_univ_two, he0, he1, hα]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply profileLower_mono_all
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have := hv z hz
  linarith

end Goldbach1745928.V7.Weight
