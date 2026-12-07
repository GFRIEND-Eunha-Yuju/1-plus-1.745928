import Goldbach1745928.V7.Weight.BuchstabProfile
import Goldbach1745928.V7.Weight.BuchstabS3

/-!
# Exact reduction of the `S₃` tree (formula (B); eunha2)

`s3TreeDensity = U(single, α, T) − s3Gain` with
`s3Gain = L(s3D2, last, s3Cap2) − L(s3D2, last, T ∘ t₀)`.
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set

theorem integrableOn_of_bdd {n : ℕ} {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ t ∈ D, |f t| ≤ C) : IntegrableOn f D :=
  Measure.integrableOn_of_bounded (M := C) hb.measure_lt_top.ne hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem hD fun t ht => by rw [Real.norm_eq_abs]; exact hC t ht)

theorem snoc2_zero (s : Fin 1 → ℝ) (u : ℝ) : (Fin.snoc s u : Fin 2 → ℝ) 0 = s 0 := rfl
theorem snoc2_one (s : Fin 1 → ℝ) (u : ℝ) : (Fin.snoc s u : Fin 2 → ℝ) 1 = u := by
  simp [Fin.snoc]

/-- Residual of the single-mark cap. -/
noncomputable def s3R (t0 : ℝ) : ℝ := singleCap t0 - t0

theorem s3R_bounds {t0 : ℝ} (h1 : α3 ≤ t0) (h2 : t0 < d03) : 3 / 10 ≤ s3R t0 ∧ s3R t0 ≤ 1 := by
  have a := half_le_singleCap t0
  have b := singleCap_lt t0
  unfold s3R; norm_num [α3, d03] at h1 h2
  constructor <;> linarith

noncomputable def s3Uh (t : Fin 1 → ℝ) : ℝ := pU (s3R (t 0) / hRoot) / (hRoot * t 0)
noncomputable def s3Ua (t : Fin 1 → ℝ) : ℝ := pU (s3R (t 0) / α3) / (α3 * t 0)

theorem measurable_s3R : Measurable fun t : Fin 1 → ℝ => s3R (t 0) :=
  measurable_singleCap.sub (measurable_pi_apply 0)

theorem integrableOn_s3U (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun t : Fin 1 → ℝ => pU (s3R (t 0) / c) / (c * t 0)) (singleDomain α3 d03) := by
  refine integrableOn_of_bdd (measurableSet_singleDomain _ _) (singleDomain_bounded _ _)
    ((continuous_pU.measurable.comp (measurable_s3R.div_const _)).div
      (measurable_const.mul (measurable_pi_apply 0))) (C := profC / (c * α3)) fun t ht => ?_
  have h1 : α3 ≤ t 0 := ht.1
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  have hb := pU_bounds (s3R (t 0) / c)
  have hd : 0 < c * t 0 := mul_pos hc (by linarith)
  rw [abs_div, abs_of_nonneg hb.1, abs_of_pos hd]
  calc pU (s3R (t 0) / c) / (c * t 0) ≤ profC / (c * t 0) :=
        div_le_div_of_nonneg_right hb.2 hd.le
    _ ≤ profC / (c * α3) := div_le_div_of_nonneg_left (hb.1.trans hb.2) (mul_pos hc hα)
        (mul_le_mul_of_nonneg_left h1 hc.le)

/-- The upper density at cutoff `c` in `pU` form. -/
theorem upperDensity_single_eq (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 3 / 10) :
    upperDensity (singleDomain α3 d03) (constCut c) (fun t => singleCap (t 0)) =
      4 * ∫ t in singleDomain α3 d03, pU (s3R (t 0) / c) / (c * t 0) := by
  unfold upperDensity
  congr 1
  refine setIntegral_congr_fun (measurableSet_singleDomain _ _) fun t ht => ?_
  have hR := s3R_bounds ht.1 ht.2
  simp only [residual, constCut, Fin.sum_univ_one, Fin.prod_univ_one]
  rw [← pU_eq]
  · rfl
  · show 1 ≤ (singleCap (t 0) - t 0) / c
    rw [le_div_iff₀ hc]; unfold s3R at hR; linarith

noncomputable def s3L (t : Fin 2 → ℝ) : ℝ := pL ((s3R (t 0) - t 1) / t 1) / (t 1 * (t 0 * t 1))

theorem measurable_s3L : Measurable s3L := by
  have m0 : Measurable fun t : Fin 2 → ℝ => t 0 := measurable_pi_apply 0
  have m1 : Measurable fun t : Fin 2 → ℝ => t 1 := measurable_pi_apply 1
  have mR : Measurable fun t : Fin 2 → ℝ => s3R (t 0) :=
    (measurable_singleCap.comp (measurable_pi_lambda _ fun _ => m0)).sub m0
  exact (continuous_pL.measurable.comp ((mR.sub m1).div m1)).div (m1.mul (m0.mul m1))

theorem integrableOn_s3L : IntegrableOn s3L s3D2 := by
  refine integrableOn_of_bdd measurableSet_s3D2 bounded_s3D2 measurable_s3L
    (C := profC / (hRoot * (α3 * hRoot))) fun t ht => ?_
  obtain ⟨a, b, c, d⟩ := mem_s3D2.mp ht
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  have hb := pL_bounds ((s3R (t 0) - t 1) / t 1)
  have h1 : 0 < t 1 := by linarith
  have h0 : 0 < t 0 := by linarith
  have hd : 0 < t 1 * (t 0 * t 1) := mul_pos h1 (mul_pos h0 h1)
  unfold s3L
  rw [abs_div, abs_of_nonneg hb.1, abs_of_pos hd]
  calc _ ≤ profC / (t 1 * (t 0 * t 1)) := div_le_div_of_nonneg_right hb.2 hd.le
    _ ≤ profC / (hRoot * (α3 * hRoot)) := by
        apply div_le_div_of_nonneg_left (hb.1.trans hb.2) (mul_pos hh (mul_pos hα hh))
        exact mul_le_mul c (mul_le_mul a c hh.le (by linarith)) (by positivity) h1.le

theorem lowerDensity_s3D2_base :
    lowerDensity s3D2 lastCut (fun t => singleCap (t 0)) =
      4 * ∫ s in singleDomain α3 d03, ∫ u in Ico hRoot α3,
        pL ((s3R (s 0) - u) / u) / (u * (s 0 * u)) := by
  unfold lowerDensity
  congr 1
  rw [setIntegral_congr_fun measurableSet_s3D2 (g := s3L) fun t ht => ?_]
  · unfold s3D2
    rw [setIntegral_extendDomain _ _ _ s3L integrableOn_s3L (measurableSet_singleDomain _ _)
      measurable_const]
    refine setIntegral_congr_fun (measurableSet_singleDomain _ _) fun s _ => ?_
    simp only [constCut, s3L, snoc2_zero, snoc2_one]
  · obtain ⟨a, b, c, d⟩ := mem_s3D2.mp ht
    have hR := s3R_bounds a b
    have h1 : 0 < t 1 := by norm_num [hRoot] at c; linarith
    simp only [residual, lastCut, Fin.sum_univ_two, Fin.prod_univ_two, s3L]
    have e : Fin.last 1 = (1 : Fin 2) := rfl
    rw [e, pL_eq]
    · unfold s3R; ring_nf
    · rw [le_div_iff₀ h1]; norm_num [α3] at d; linarith

theorem s3_inner (s : Fin 1 → ℝ) (hs : s ∈ singleDomain α3 d03) :
    ∫ u in Ico hRoot α3, pL ((s3R (s 0) - u) / u) / (u * (s 0 * u)) = s3Uh s - s3Ua s := by
  have hR := s3R_bounds hs.1 hs.2
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  have h0 : 0 < s 0 := lt_of_lt_of_le hα hs.1
  have hle : hRoot ≤ α3 := by norm_num [hRoot, α3]
  rw [setIntegral_congr_fun measurableSet_Ico
    (g := fun u => (1 / s 0) * (pL (s3R (s 0) / u - 1) / u ^ 2)) fun u hu => ?_]
  · rw [integral_const_mul, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle,
      ← upperB hh hle (by rw [lt_div_iff₀ hα]; norm_num [α3]; linarith)]
    unfold s3Uh s3Ua
    field_simp
  · have hu0 : 0 < u := lt_of_lt_of_le hh hu.1
    simp only
    rw [div_sub_one hu0.ne']
    field_simp

theorem s3_upper_split :
    upperDensity (singleDomain α3 d03) (constCut hRoot) (fun t => singleCap (t 0)) =
      upperDensity (singleDomain α3 d03) (constCut α3) (fun t => singleCap (t 0)) +
        lowerDensity s3D2 lastCut (fun t => singleCap (t 0)) := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  rw [upperDensity_single_eq hRoot hh (by norm_num [hRoot]),
    upperDensity_single_eq α3 hα (by norm_num [α3]), lowerDensity_s3D2_base,
    setIntegral_congr_fun (measurableSet_singleDomain _ _) s3_inner]
  have i1 := integrableOn_s3U hRoot hh
  have i2 := integrableOn_s3U α3 hα
  rw [integral_sub (f := s3Uh) (g := s3Ua) i1 i2]
  unfold s3Uh s3Ua
  ring

noncomputable def s3Gain : ℝ :=
  lowerDensity s3D2 lastCut s3Cap2 - lowerDensity s3D2 lastCut (fun t => singleCap (t 0))

theorem s3TreeDensity_eq : s3TreeDensity =
    upperDensity (singleDomain α3 d03) (constCut α3) (fun t => singleCap (t 0)) - s3Gain := by
  unfold s3TreeDensity s3Gain
  rw [s3_upper_split]
  ring

end Goldbach1745928.V7.Weight
