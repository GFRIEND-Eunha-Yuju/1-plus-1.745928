import Goldbach1745928.V7.Weight.CertPairFast
import Mathlib.MeasureTheory.Integral.Prod
import Goldbach1745928.V7.Weight.CertSingle

/-!
# Reduction of the pair lower densities to iterated interval integrals

Mirror copies of `pairDomain`, `pairCapRaw`, `pairCap` (definitionally equal to `Terms.lean`).
`lowerDensity (pairDomain …) α pairCap ≥ ∫ₐᵇ ∫_{ys}^{top x} k(x,y) dy dx` with the integrand
`k = certK c d` obtained from `pairCap ≥ v(t₀)` (`v(t₀) - t₀ = c - d t₀` on the domain).
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

/-- Copy of `Terms.pairDomain`. -/
def certPairDomain (a b c d : ℝ) : Set (Fin 2 → ℝ) :=
  {t | a ≤ t 0 ∧ t 0 < b ∧ c ≤ t 1 ∧ t 1 < d ∧ t 1 < t 0}

/-- Copy of `Terms.pairCapRaw`. -/
noncomputable def certPairCapRaw (t : Fin 2 → ℝ) : ℝ :=
  if t 0 ≤ 25 / 128 then
    max (max (max (capV1 (t 0)) (capV1 (t 1))) (max (capV1 (t 0 + t 1)) (capW (t 0) (t 1) (9 / 100))))
      (max (capW (t 0) (9 / 100) (t 1)) (1 / 2))
  else max (capV1 (t 0)) (1 / 2)

/-- Copy of `Terms.pairCap`. -/
noncomputable def certPairCap (t : Fin 2 → ℝ) : ℝ :=
  if t 0 + t 1 + 2 * (9 / 100) < certPairCapRaw t then certPairCapRaw t else 1 / 2

theorem certPairCapRaw_ge (t : Fin 2 → ℝ) : capV1 (t 0) ≤ certPairCapRaw t := by
  unfold certPairCapRaw
  split_ifs
  · exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  · exact le_max_left _ _

/-- Pointwise comparison of the lower integrand with `certK`. -/
theorem cert_pair_pointwise {c d : ℝ} {t : Fin 2 → ℝ} (h0 : 0 < t 0) (h1 : 0 < t 1)
    (hv : capV1 (t 0) - t 0 = c - d * t 0) (hlt : certPairCap t < 3 / 5)
    (hsum : 6 / 25 ≤ t 0 + t 1) :
    certK c d (t 0) (t 1) ≤
      4 * (profileLower (residual (fun _ => (9 / 100 : ℝ)) certPairCap t) /
        ((9 / 100 : ℝ) * ∏ i, t i)) := by
  unfold certK residual
  rw [Fin.sum_univ_two, Fin.prod_univ_two]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hres4 : (certPairCap t - (t 0 + t 1)) / (9 / 100) ≤ 4 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hge := certPairCapRaw_ge t
  by_cases hc : t 0 + t 1 + 2 * (9 / 100) < certPairCapRaw t
  · have hcap : certPairCap t = certPairCapRaw t := by unfold certPairCap; rw [if_pos hc]
    apply cert_profileLower_mono' _ hres4
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [hcap]; linarith
  · rw [cert_profileLower_of_le_two]
    · exact cert_profileLower_nonneg' _
    · rw [div_le_iff₀ (by norm_num)]; rw [not_lt] at hc; linarith

/-! ## Iterated integral over `{a ≤ x < b, ys ≤ y < top x}` -/

/-- `top x = x` (diagonal mode) or `ye`. -/
def certTop (diag : Bool) (ye x : ℝ) : ℝ := if diag then x else ye

def certRegion (diag : Bool) (a b ys ye : ℝ) : Set (ℝ × ℝ) :=
  {z | a ≤ z.1 ∧ z.1 < b ∧ ys ≤ z.2 ∧ z.2 < certTop diag ye z.1}

theorem measurableSet_certRegion (diag : Bool) (a b ys ye : ℝ) :
    MeasurableSet (certRegion diag a b ys ye) := by
  have h1 : Measurable fun z : ℝ × ℝ => z.1 := measurable_fst
  have h2 : Measurable fun z : ℝ × ℝ => z.2 := measurable_snd
  have ht : Measurable fun z : ℝ × ℝ => certTop diag ye z.1 := by
    cases diag
    · simp only [certTop]; exact measurable_const
    · simp only [certTop]; exact h1
  exact (measurableSet_le measurable_const h1).inter ((measurableSet_lt h1 measurable_const).inter
    ((measurableSet_le measurable_const h2).inter (measurableSet_lt h2 ht)))

theorem certRegion_subset (diag : Bool) {a b ys ye : ℝ} (hye : diag = false → True) :
    certRegion diag a b ys ye ⊆ Icc a b ×ˢ Icc ys (max b ye) := by
  intro z hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  refine ⟨⟨h1, h2.le⟩, h3, ?_⟩
  cases diag
  · simp only [certTop] at h4; exact h4.le.trans (le_max_right _ _)
  · simp only [certTop] at h4; exact (h4.trans h2).le.trans (le_max_left _ _)

theorem volume_certRegion_ne_top (diag : Bool) (a b ys ye : ℝ) :
    volume (certRegion diag a b ys ye) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (measure_mono (certRegion_subset diag (fun _ => trivial)))
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc, ENNReal.mul_eq_top]

theorem cert_iterated {diag : Bool} {a b ys ye : ℝ} (hab : a ≤ b)
    (htop : ∀ x ∈ Ico a b, ys ≤ certTop diag ye x) {K : ℝ × ℝ → ℝ}
    (hK : IntegrableOn K (certRegion diag a b ys ye)) :
    (∫ z in certRegion diag a b ys ye, K z) =
        ∫ x in a..b, ∫ y in ys..certTop diag ye x, K (x, y) ∧
      IntervalIntegrable (fun x => ∫ y in ys..certTop diag ye x, K (x, y)) volume a b := by
  set E := certRegion diag a b ys ye
  have hE := measurableSet_certRegion diag a b ys ye
  have hI : Integrable (E.indicator K) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hE).2 hK
  set F : ℝ → ℝ := fun x => ∫ y in ys..certTop diag ye x, K (x, y)
  have hslice : ∀ x, (∫ y, E.indicator K (x, y)) = (Ico a b).indicator F x := by
    intro x
    by_cases hx : x ∈ Ico a b
    · rw [indicator_of_mem hx]
      have : (fun y => E.indicator K (x, y)) = (Ico ys (certTop diag ye x)).indicator
          (fun y => K (x, y)) := by
        funext y
        by_cases hy : y ∈ Ico ys (certTop diag ye x)
        · rw [indicator_of_mem hy, indicator_of_mem]; exact ⟨hx.1, hx.2, hy.1, hy.2⟩
        · rw [indicator_of_notMem hy, indicator_of_notMem]
          intro hz; exact hy ⟨hz.2.2.1, hz.2.2.2⟩
      rw [this, MeasureTheory.integral_indicator measurableSet_Ico]
      show _ = ∫ y in ys..certTop diag ye x, K (x, y)
      rw [intervalIntegral.integral_of_le (htop x hx),
        integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
    · rw [indicator_of_notMem hx]
      have : (fun y => E.indicator K (x, y)) = fun _ => 0 := by
        funext y; apply indicator_of_notMem; intro hz; exact hx ⟨hz.1, hz.2.1⟩
      rw [this, MeasureTheory.integral_zero]
  have hprod := MeasureTheory.integral_prod (E.indicator K) hI
  have hleft := hI.integral_prod_left
  simp only [hslice] at hprod hleft
  have hIF : IntegrableOn F (Ico a b) := (integrable_indicator_iff measurableSet_Ico).1 hleft
  refine ⟨?_, ?_⟩
  · rw [← MeasureTheory.integral_indicator hE, Measure.volume_eq_prod, hprod,
      MeasureTheory.integral_indicator measurableSet_Ico, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
  · rw [intervalIntegrable_iff_integrableOn_Ico_of_le hab]; exact hIF

theorem certK_le_bound {c d x y a ys : ℝ} (ha : 0 < a) (hys : 0 < ys) (hx : a ≤ x) (hy : ys ≤ y)
    (hs : (c - d * x - y) / (9 / 100) ≤ 4) :
    ‖certK c d x y‖ ≤ 4 * (profileLower 4 / (9 / 100 * (a * ys))) := by
  have hx0 : 0 < x := lt_of_lt_of_le ha hx
  have hy0 : 0 < y := lt_of_lt_of_le hys hy
  have hk0 := certK_nonneg (c := c) (d := d) hx0 hy0
  rw [Real.norm_eq_abs, abs_of_nonneg hk0]
  unfold certK
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hf := cert_profileLower_mono' hs le_rfl
  have hf0 := cert_profileLower_nonneg' ((c - d * x - y) / (9 / 100))
  calc profileLower ((c - d * x - y) / (9 / 100)) / (9 / 100 * (x * y))
      ≤ profileLower 4 / (9 / 100 * (x * y)) := by gcongr
    _ ≤ profileLower 4 / (9 / 100 * (a * ys)) := by
      apply div_le_div_of_nonneg_left (cert_profileLower_nonneg' 4) (by positivity)
      gcongr

theorem cert_pair_reduce {c d a b ys ye : ℝ} {diag : Bool} {A B C Dd : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hys : 0 < ys)
    (htop : ∀ x ∈ Ico a b, ys ≤ certTop diag ye x)
    (hD : certPairDomain A B C Dd =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹' certRegion diag a b ys ye)
    (hmeas : Measurable certPairCap) (hlt : ∀ t : Fin 2 → ℝ, 0 ≤ t 1 → certPairCap t < 3 / 5)
    (hv : ∀ z ∈ certRegion diag a b ys ye, capV1 z.1 - z.1 = c - d * z.1)
    (hsum : ∀ z ∈ certRegion diag a b ys ye, 6 / 25 ≤ z.1 + z.2)
    (hs4 : ∀ z ∈ certRegion diag a b ys ye, (c - d * z.1 - z.2) / (9 / 100) ≤ 4) :
    (∫ x in a..b, certInner c d diag ys ye x) ≤
        lowerDensity (certPairDomain A B C Dd) (certConstCut (9 / 100)) certPairCap ∧
      IntervalIntegrable (certInner c d diag ys ye) volume a b := by
  set R := certRegion diag a b ys ye
  set e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hR := measurableSet_certRegion diag a b ys ye
  have he0 : ∀ z : ℝ × ℝ, e.symm z 0 = z.1 := fun z => rfl
  have he1 : ∀ z : ℝ × ℝ, e.symm z 1 = z.2 := fun z => rfl
  have hmem : ∀ z ∈ R, a ≤ z.1 ∧ ys ≤ z.2 := fun z hz => ⟨hz.1, hz.2.2.1⟩
  set g : (Fin 2 → ℝ) → ℝ := fun t =>
    profileLower (residual (certConstCut (9 / 100)) certPairCap t) /
      (certConstCut (9 / 100) t * ∏ i, t i)
  set K : ℝ × ℝ → ℝ := fun z => certK c d z.1 z.2
  have hK_meas : Measurable K := by
    have hp := cert_continuous_profileLower.measurable
    simp only [K, certK]
    fun_prop
  have hg_meas : Measurable fun z => g (e.symm z) := by
    have hp := cert_continuous_profileLower.measurable
    have hc : Measurable fun z : ℝ × ℝ => certPairCap (e.symm z) := hmeas.comp e.symm.measurable
    simp only [g, residual, certConstCut, Fin.sum_univ_two, Fin.prod_univ_two, he0, he1]
    fun_prop
  have hKint : IntegrableOn K R := by
    refine Measure.integrableOn_of_bounded (volume_certRegion_ne_top diag a b ys ye)
      hK_meas.aestronglyMeasurable (M := 4 * (profileLower 4 / (9 / 100 * (a * ys)))) ?_
    filter_upwards [ae_restrict_mem hR] with z hz
    exact certK_le_bound ha hys (hmem z hz).1 (hmem z hz).2 (hs4 z hz)
  have hres : ∀ z ∈ R, residual (certConstCut (9 / 100)) certPairCap (e.symm z) ≤ 4 := by
    intro z hz
    unfold residual certConstCut
    rw [Fin.sum_univ_two, he0, he1, div_le_iff₀ (by norm_num)]
    have := hlt (e.symm z) (by rw [he1]; linarith [(hmem z hz).2])
    linarith [hsum z hz]
  have hGint : IntegrableOn (fun z => 4 * g (e.symm z)) R := by
    refine Measure.integrableOn_of_bounded (volume_certRegion_ne_top diag a b ys ye)
      (hg_meas.const_mul 4).aestronglyMeasurable
      (M := 4 * (profileLower 4 / (9 / 100 * (a * ys)))) ?_
    filter_upwards [ae_restrict_mem hR] with z hz
    have hx := (hmem z hz).1
    have hy := (hmem z hz).2
    have hx0 : 0 < z.1 := lt_of_lt_of_le ha hx
    have hy0 : 0 < z.2 := lt_of_lt_of_le hys hy
    have hf0 := cert_profileLower_nonneg' (residual (certConstCut (9 / 100)) certPairCap (e.symm z))
    have hf := cert_profileLower_mono' (hres z hz) le_rfl
    have hprod : (certConstCut (9 / 100) (e.symm z) * ∏ i, e.symm z i) = 9 / 100 * (z.1 * z.2) := by
      simp only [certConstCut, Fin.prod_univ_two, he0, he1]
    simp only [g, hprod]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc _ ≤ profileLower 4 / (9 / 100 * (z.1 * z.2)) := by gcongr
      _ ≤ profileLower 4 / (9 / 100 * (a * ys)) := by
        apply div_le_div_of_nonneg_left (cert_profileLower_nonneg' 4) (by positivity)
        gcongr
  obtain ⟨hiter, hII⟩ := cert_iterated hab htop hKint
  refine ⟨?_, hII⟩
  unfold lowerDensity
  rw [hD]
  have hpres := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun z => g (e.symm z)) R
  have hge : ∀ t, g t = g (e.symm (e t)) := fun t => by rw [e.symm_apply_apply]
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
  have := cert_pair_pointwise (c := c) (d := d) (t := e.symm z) (by rw [he0]; exact hx0)
    (by rw [he1]; exact hy0) (by rw [he0]; exact hv z hz)
    (hlt _ (by rw [he1]; exact hy0.le)) (by rw [he0, he1]; exact hsum z hz)
  rw [he0, he1] at this
  exact this

theorem cert_capV1_ge_d0 {u : ℝ} (h : 25 / 128 ≤ u) : capV1 u = 57 / 64 - 3 * u / 2 := by
  unfold capV1
  rw [min_eq_right]
  rw [le_min_iff]; constructor <;> linarith

theorem cert_capV1_le_d0 {u : ℝ} (h : u ≤ 25 / 128) : capV1 u = (1 + u) / 2 := by
  unfold capV1
  rw [min_eq_left, min_eq_left] <;> linarith [min_le_left ((1 + u) / 2) ((32 - 34 * u) / 39)]

end Goldbach1745928.V7.Weight
