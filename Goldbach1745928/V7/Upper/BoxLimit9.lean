import Goldbach1745928.V7.Upper.BoxLimit8

/-!
# V7 §4, limit of the four-mark density: the integrand of (U) is bounded
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer Sieve

/-- The integrand of (U) (with `f = vf`). -/
noncomputable def Uint (t : Fin 3 → ℝ) : ℝ :=
  (vf ((ΘU - (t 0 + t 1 + t 2)) / t 2) -
    vf ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2)) / (t 0 * t 1 * t 2 ^ 2)

theorem UStar_eq (F : ℝ → ℝ) : UStar F vf = 4 / ρU * F (ΘU / ρU) +
    4 * ∫ t in threeMarkDomain, Uint t := rfl

/-- The bound of the integrand of (U). -/
noncomputable def UM : ℝ := 48 * Real.exp 3 / ρU ^ 4

theorem abs_vf_sub_le_one (a b : ℝ) : |vf a - vf b| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [vf_nonneg' a, vf_nonneg' b, vf_le_one a, vf_le_one b]

theorem abs_Uint_le {t : Fin 3 → ℝ} (ht : t ∈ threeMarkDomain) : |Uint t| ≤ UM := by
  obtain ⟨p2, p21, p10, p0⟩ := ht
  have hρ : (0:ℝ) < ρU := by norm_num [ρU]
  have h3 := three_rho_lt
  have hv := rho_add_two_le_vCap (t := t 0) (by linarith) p0.le
  have hT := bl_vCap_le_T3Cap (t 0) (t 1) (t 2)
  set s := ρU / t 2 - 1
  have hs : s = (ρU - t 2) / t 2 := by simp only [s]; field_simp
  have ha : s ≤ (ΘU - (t 0 + t 1 + t 2)) / t 2 := by
    rw [hs]; exact div_le_div_of_nonneg_right (by linarith) p2.le
  have hb : s ≤ (T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2 := by
    rw [hs]; exact div_le_div_of_nonneg_right (by linarith) p2.le
  set D := |vf ((ΘU - (t 0 + t 1 + t 2)) / t 2) -
    vf ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2)|
  have hD : D ≤ 2 * Real.exp 3 * Real.exp (-(ρU / t 2)) := by
    have e3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rcases le_or_gt 1 s with h1 | h1
    · refine (abs_vf_sub_le h1 ha hb).trans (le_of_eq ?_)
      rw [e3, show -s = 1 + -(ρU / t 2) by simp only [s]; ring, Real.exp_add]; ring
    · refine (abs_vf_sub_le_one _ _).trans ?_
      have : Real.exp (-2) ≤ Real.exp (-(ρU / t 2)) := Real.exp_le_exp.2 (by simp only [s] at h1; linarith)
      have e1 : Real.exp 3 * Real.exp (-2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      nlinarith [Real.exp_pos 3]
  have hexp := exp_neg_le_pow (div_pos hρ p2)
  rw [show 24 / (ρU / t 2) ^ 4 = 24 * t 2 ^ 4 / ρU ^ 4 by field_simp] at hexp
  have hden : t 2 ^ 4 ≤ t 0 * t 1 * t 2 ^ 2 := by
    have : t 2 * t 2 ≤ t 0 * t 1 := by nlinarith
    nlinarith [pow_pos p2 2]
  unfold Uint
  have p4 := pow_pos p2 4
  rw [abs_div, abs_of_pos (p4.trans_le hden)]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) p4 hden).trans ?_
  rw [div_le_iff₀ p4]
  unfold UM
  calc D ≤ 2 * Real.exp 3 * (24 * t 2 ^ 4 / ρU ^ 4) := hD.trans (by gcongr)
    _ = _ := by ring

theorem measurable_Uint : Measurable Uint := by
  have h0 : Measurable (fun t : Fin 3 → ℝ => t 0) := measurable_pi_apply 0
  have h1 : Measurable (fun t : Fin 3 → ℝ => t 1) := measurable_pi_apply 1
  have h2 : Measurable (fun t : Fin 3 → ℝ => t 2) := measurable_pi_apply 2
  have hT : Measurable (fun t : Fin 3 → ℝ => T3Cap (t 0) (t 1) (t 2)) := measurable_T3v
  unfold Uint
  refine Measurable.div ?_ ((h0.mul h1).mul (h2.pow_const 2))
  exact (continuous_vf.measurable.comp ((measurable_const.sub ((h0.add h1).add h2)).div h2)).sub
    (continuous_vf.measurable.comp ((hT.sub ((h0.add h1).add h2)).div h2))

theorem threeMarkDomain_sub : threeMarkDomain ⊆ hbox 3 0 := by
  intro t ⟨a, b, c, d⟩
  have : ρU ≤ 1 := by norm_num [ρU]
  rw [mem_hbox]; intro i
  fin_cases i <;> simp <;> constructor <;> linarith

theorem measurableSet_threeMarkDomain : MeasurableSet threeMarkDomain := by
  have h0 : Measurable (fun t : Fin 3 → ℝ => t 0) := measurable_pi_apply 0
  have h1 : Measurable (fun t : Fin 3 → ℝ => t 1) := measurable_pi_apply 1
  have h2 : Measurable (fun t : Fin 3 → ℝ => t 2) := measurable_pi_apply 2
  exact (measurableSet_lt measurable_const h2).inter ((measurableSet_lt h2 h1).inter
    ((measurableSet_lt h1 h0).inter (measurableSet_lt h0 measurable_const)))

theorem integrableOn_Uint : IntegrableOn Uint threeMarkDomain := by
  refine Measure.integrableOn_of_bounded (M := UM)
    ((measure_mono threeMarkDomain_sub).trans_lt (volume_hbox_lt_top 3 0)).ne
    measurable_Uint.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_threeMarkDomain]
  exact Eventually.of_forall fun t ht => abs_Uint_le ht

theorem md_three_sub {h ρ' : ℝ} (hh : 0 < h) (hρ1 : ρ' ≤ 1) :
    markedDensity vf (threeD h ρ') (fun t => t 2) (fun _ => ΘU) -
      markedDensity vf (threeD h ρ') (fun t => t 2) T3v = 4 * ∫ t in threeD h ρ', Uint t := by
  simp only [markedDensity_eq]
  rw [← mul_sub, ← integral_sub (integrableOn_mdI continuous_vf abs_vf_le (measurable_pi_apply 2)
    measurable_const hh measurableSet_threeD (threeD_sub hρ1) fun t ht => ht.1)
    (integrableOn_mdI continuous_vf abs_vf_le (measurable_pi_apply 2) measurable_T3v hh
      measurableSet_threeD (threeD_sub hρ1) fun t ht => ht.1)]
  congr 1
  refine setIntegral_congr_fun measurableSet_threeD fun t _ => ?_
  have hd : t 2 * (t 0 * t 1 * t 2) = t 0 * t 1 * t 2 ^ 2 := by ring
  simp only [mdI, Uint, Fin.sum_univ_three, Fin.prod_univ_three, hd, T3v]
  ring

theorem threeD_sub_TMD {h ρ' : ℝ} (hh : 0 < h) (hρ : ρ' ≤ ρU) : threeD h ρ' ⊆ threeMarkDomain :=
  fun _ ⟨a, b, c, d⟩ => ⟨by linarith, b, c, by linarith⟩

theorem volume_TMD_diff {h ρ' : ℝ} (hh : 0 < h) (hρ : ρ' ≤ ρU) :
    volume.real (threeMarkDomain \ threeD h ρ') ≤ h + (ρU - ρ') := by
  have hsub : threeMarkDomain \ threeD h ρ' ⊆
      Icc (fun _ => 0) ![1, 1, h] ∪ Icc ![ρ', 0, 0] ![ρU, 1, 1] := by
    rintro t ⟨⟨a, b, c, d⟩, ht⟩
    have : ρU ≤ 1 := by norm_num [ρU]
    simp only [threeD, mem_ofPred_eq, not_and_or, not_le, not_lt] at ht
    simp only [mem_union, Set.mem_Icc, Pi.le_def]
    rcases ht with h1 | h1 | h1 | h1
    · left; constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
    · linarith
    · linarith
    · right; constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
  have h1 : volume (Icc (fun _ => (0:ℝ)) ![1, 1, h]) = ENNReal.ofReal h := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_three]; simp
  have h2 : volume (Icc ![ρ', 0, 0] ![ρU, 1, 1]) = ENNReal.ofReal (ρU - ρ') := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_three]; simp
  have hv : volume (threeMarkDomain \ threeD h ρ') ≤ ENNReal.ofReal (h + (ρU - ρ')) := by
    rw [ENNReal.ofReal_add hh.le (by linarith)]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h1, h2]))
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) hv

theorem abs_int_Uint_diff {h ρ' : ℝ} (hh : 0 < h) (hρ : ρ' ≤ ρU) :
    |(∫ t in threeMarkDomain, Uint t) - ∫ t in threeD h ρ', Uint t| ≤ UM * (h + (ρU - ρ')) := by
  rw [← setIntegral_sdiff measurableSet_threeD integrableOn_Uint (threeD_sub_TMD hh hρ)]
  have hfin : volume (threeMarkDomain \ threeD h ρ') < ⊤ :=
    (measure_mono (sdiff_subset.trans threeMarkDomain_sub)).trans_lt (volume_hbox_lt_top 3 0)
  have := norm_setIntegral_le_of_norm_le_const hfin (C := UM) (f := Uint)
    fun t ht => abs_Uint_le ht.1
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  have : 0 ≤ UM := by unfold UM; positivity
  exact mul_le_mul_of_nonneg_left (volume_TMD_diff hh hρ) this

theorem continuousAt_ref : ContinuousAt (fun x => Ft (ΘU / x) / x) ρU := by
  have hρ : ρU ≠ 0 := by norm_num [ρU]
  exact (continuous_Ft.continuousAt.comp (continuousAt_const.div continuousAt_id hρ)).div
    continuousAt_id hρ

end Goldbach1745928.V7.Upper
