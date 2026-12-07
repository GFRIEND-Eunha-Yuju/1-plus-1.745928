import Goldbach1745928.V7.Weight.BuchstabS3Red

/-!
# `S₃` gain: reduction to an iterated interval integral (eunha2)

`s3Gain = 4 ∫_α^{d₀} ψ`, `ψ x = ∫_h^α s3K x u du`,
`s3K x u = [pL((C(x,u) - x - u)/u) - pL((T(x) - x - u)/u)] / (u (x u))`.
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set intervalIntegral

noncomputable def s3C (x u : ℝ) : ℝ :=
  max (max (singleCap x) (capV1 u)) (max (capV1 (x + u)) (capW x u u))

noncomputable def s3K (x u : ℝ) : ℝ :=
  (pL ((s3C x u - x - u) / u) - pL ((singleCap x - x - u) / u)) / (u * (x * u))

theorem measurable_singleCap' : Measurable singleCap := by
  have hc : Measurable fun u : ℝ => max (capV1 u) (1 / 2) :=
    (continuous_capV1.max continuous_const).measurable
  show Measurable fun u : ℝ =>
    if 2 * u < max (capV1 u) (1 / 2) then max (capV1 u) (1 / 2) else 1 / 2
  exact Measurable.ite (measurableSet_lt (measurable_const.mul measurable_id) hc) hc
    measurable_const

theorem measurable_s3K : Measurable (Function.uncurry s3K) := by
  have m0 : Measurable fun p : ℝ × ℝ => p.1 := measurable_fst
  have m1 : Measurable fun p : ℝ × ℝ => p.2 := measurable_snd
  have hv : Measurable capV1 := continuous_capV1.measurable
  have hT : Measurable fun p : ℝ × ℝ => singleCap p.1 := measurable_singleCap'.comp m0
  have hC : Measurable fun p : ℝ × ℝ => s3C p.1 p.2 :=
    (hT.max (hv.comp m1)).max ((hv.comp (m0.add m1)).max (measurable_capW m0 m1 m1))
  have hp := continuous_pL.measurable
  exact ((hp.comp (((hC.sub m0).sub m1).div m1)).sub
    (hp.comp (((hT.sub m0).sub m1).div m1))).div (m1.mul (m0.mul m1))

theorem s3K_nonneg {x u : ℝ} (hx : 0 < x) (hu : 0 < u) : 0 ≤ s3K x u := by
  unfold s3K
  apply div_nonneg _ (by positivity)
  have : singleCap x ≤ s3C x u := (le_max_left _ _).trans (le_max_left _ _)
  have : (singleCap x - x - u) / u ≤ (s3C x u - x - u) / u :=
    div_le_div_of_nonneg_right (by linarith) hu.le
  linarith [pL_mono this]

theorem s3K_abs_le {x u a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : a ≤ x) (hu : b ≤ u) :
    |s3K x u| ≤ profC / (b * (a * b)) := by
  have h1 := pL_bounds ((s3C x u - x - u) / u)
  have h2 := pL_bounds ((singleCap x - x - u) / u)
  have hd : 0 < u * (x * u) := by have := lt_of_lt_of_le ha hx; have := lt_of_lt_of_le hb hu; positivity
  unfold s3K
  rw [abs_div, abs_of_pos hd]
  calc _ ≤ profC / (u * (x * u)) := div_le_div_of_nonneg_right (abs_sub_le_iff.2
        ⟨by linarith, by linarith⟩) hd.le
    _ ≤ profC / (b * (a * b)) := by
        apply div_le_div_of_nonneg_left (h1.1.trans h1.2) (by positivity)
        exact mul_le_mul hu (mul_le_mul hx hu hb.le (by linarith)) (by positivity) (by linarith)

theorem singleCap_eq_s3 {x : ℝ} (h1 : 0 < x) (h2 : x ≤ 25 / 128) : singleCap x = (1 + x) / 2 := by
  have hv := cert_capV1_le_d0 h2
  have hm : max (capV1 x) (1 / 2) = (1 + x) / 2 := by rw [hv]; exact max_eq_left (by linarith)
  unfold singleCap
  rw [hm, if_pos (by linarith)]

theorem s3_residual_pL {T : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ} (ht : t ∈ s3D2)
    (hT : singleCap (t 0) ≤ T t) :
    profileLower (residual lastCut T t) / (lastCut t * ∏ i, t i) =
      pL ((T t - t 0 - t 1) / t 1) / (t 1 * (t 0 * t 1)) := by
  obtain ⟨a, b, c, d⟩ := mem_s3D2.mp ht
  norm_num [α3, d03, hRoot] at a b c d
  have h1 : 0 < t 1 := by linarith
  have hh := half_le_singleCap (t 0)
  have e : Fin.last 1 = (1 : Fin 2) := rfl
  have hs : (∑ i, t i) = t 0 + t 1 := by simp [Fin.sum_univ_succ]
  have hp : (∏ i, t i) = t 0 * t 1 := by simp [Fin.prod_univ_succ]
  unfold residual lastCut
  rw [hs, hp, e, pL_eq, sub_sub]
  rw [le_div_iff₀ h1]; linarith

theorem s3_integrableOn_pL {T : (Fin 2 → ℝ) → ℝ} (hTm : Measurable T) :
    IntegrableOn (fun t : Fin 2 → ℝ => pL ((T t - t 0 - t 1) / t 1) / (t 1 * (t 0 * t 1)))
      s3D2 := by
  have m0 : Measurable fun t : Fin 2 → ℝ => t 0 := measurable_pi_apply 0
  have m1 : Measurable fun t : Fin 2 → ℝ => t 1 := measurable_pi_apply 1
  refine integrableOn_of_bdd measurableSet_s3D2 bounded_s3D2
    ((continuous_pL.measurable.comp (((hTm.sub m0).sub m1).div m1)).div (m1.mul (m0.mul m1)))
    (C := profC / (hRoot * (α3 * hRoot))) fun t ht => ?_
  obtain ⟨a, b, c, d⟩ := mem_s3D2.mp ht
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  have hb := pL_bounds ((T t - t 0 - t 1) / t 1)
  have h1 : 0 < t 1 := by linarith
  have h0 : 0 < t 0 := by linarith
  have hd : 0 < t 1 * (t 0 * t 1) := mul_pos h1 (mul_pos h0 h1)
  rw [abs_div, abs_of_nonneg hb.1, abs_of_pos hd]
  calc _ ≤ profC / (t 1 * (t 0 * t 1)) := div_le_div_of_nonneg_right hb.2 hd.le
    _ ≤ profC / (hRoot * (α3 * hRoot)) := by
        apply div_le_div_of_nonneg_left (hb.1.trans hb.2) (mul_pos hh (mul_pos hα hh))
        exact mul_le_mul c (mul_le_mul a c hh.le (by linarith)) (by positivity) h1.le

theorem s3Gain_eq_set : s3Gain = 4 * ∫ t in s3D2, s3K (t 0) (t 1) := by
  have mT : Measurable fun t : Fin 2 → ℝ => singleCap (t 0) :=
    measurable_singleCap'.comp (measurable_pi_apply 0)
  unfold s3Gain lowerDensity
  rw [setIntegral_congr_fun measurableSet_s3D2 fun t ht => s3_residual_pL (T := s3Cap2) ht
      ((le_max_left _ _).trans (le_max_left _ _)),
    setIntegral_congr_fun measurableSet_s3D2 fun t ht =>
      s3_residual_pL (T := fun t => singleCap (t 0)) ht le_rfl,
    ← mul_sub, ← integral_sub (s3_integrableOn_pL s3Cap2PW.meas) (s3_integrableOn_pL mT)]
  congr 1
  refine setIntegral_congr_fun measurableSet_s3D2 fun t _ => ?_
  simp only [s3K]
  rw [← sub_div]
  rfl

theorem s3_integrableOn_K : IntegrableOn (fun t : Fin 2 → ℝ => s3K (t 0) (t 1)) s3D2 := by
  have hm : Measurable fun t : Fin 2 → ℝ => Function.uncurry s3K (t 0, t 1) :=
    measurable_s3K.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  simp only [Function.uncurry_apply_pair] at hm
  refine integrableOn_of_bdd measurableSet_s3D2 bounded_s3D2 hm
    (C := profC / (hRoot * (α3 * hRoot))) fun t ht => ?_
  obtain ⟨a, b, c, d⟩ := mem_s3D2.mp ht
  exact s3K_abs_le (by norm_num [α3]) (by norm_num [hRoot]) a c

theorem s3Gain_eq : s3Gain = 4 * ∫ x in α3..d03, ∫ u in hRoot..α3, s3K x u := by
  rw [s3Gain_eq_set]
  congr 1
  have hs : s3D2 = extendDomain (singleDomain α3 d03) (constCut α3) hRoot := rfl
  rw [hs]
  refine (setIntegral_extendDomain (r := 1) (singleDomain α3 d03) (constCut α3) hRoot
    (fun t => s3K (t 0) (t 1)) (hs ▸ s3_integrableOn_K)
    (measurableSet_singleDomain _ _) measurable_const).trans ?_
  simp only [constCut, snoc2_zero, snoc2_one]
  have hD : singleDomain α3 d03 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ico α3 d03 := by
    ext t; simp [singleDomain, MeasurableEquiv.funUnique]
  rw [hD]
  have key := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun x => ∫ u in Ico hRoot α3, s3K x u) (Ico α3 d03)
  have hfun : ∀ s : Fin 1 → ℝ, (∫ u in Ico hRoot α3, s3K (s 0) u) =
      (fun x => ∫ u in Ico hRoot α3, s3K x u) (MeasurableEquiv.funUnique (Fin 1) ℝ s) := by
    intro s; simp [MeasurableEquiv.funUnique]
  simp_rw [hfun]
  erw [key]
  have hle : α3 ≤ d03 := by norm_num [α3, d03]
  have hle' : hRoot ≤ α3 := by norm_num [α3, hRoot]
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
  rw [intervalIntegral.integral_of_le hle', integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]

/-- The outer function is interval integrable. -/
theorem s3_outer_integrable :
    IntervalIntegrable (fun x => ∫ u in hRoot..α3, s3K x u) volume α3 d03 := by
  have hle : α3 ≤ d03 := by norm_num [α3, d03]
  have hle' : hRoot ≤ α3 := by norm_num [α3, hRoot]
  have hfin : (volume.prod volume) (Icc α3 d03 ×ˢ Icc hRoot α3) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hI : IntegrableOn (Function.uncurry s3K) (Icc α3 d03 ×ˢ Icc hRoot α3)
      (volume.prod volume) := by
    refine Measure.integrableOn_of_bounded (M := profC / (hRoot * (α3 * hRoot))) hfin
      measurable_s3K.aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun p hp => ?_)
    rw [Real.norm_eq_abs]
    exact s3K_abs_le (by norm_num [α3]) (by norm_num [hRoot]) hp.1.1 hp.2.1
  have hI' := hI
  rw [IntegrableOn, ← Measure.prod_restrict] at hI'
  have h2 := hI'.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
  show Integrable _ (volume.restrict (Icc α3 d03))
  refine h2.congr (ae_of_all _ fun x => ?_)
  simp only [Function.uncurry_apply_pair]
  rw [intervalIntegral.integral_of_le hle', integral_Icc_eq_integral_Ioc]

end Goldbach1745928.V7.Weight
