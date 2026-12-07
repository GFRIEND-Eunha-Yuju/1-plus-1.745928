import Goldbach1745928.V7.Transfer.UpperIgdStmt

/-!
# Upper certificate (A): the upper integrand (proof, sowon)

`upperIntegrand_proved : UpperIntegrand`. On `D` the residual parameter is `≥ 1 + c ≥ 1`,
where `0 ≤ vF ≤ 1` (`vf_lt_vF`, `vf_nonneg`, `antitoneOn_vF`, `vF 1 = 1`) and `vF` is
continuous; integrability follows as in `integrableOn_termIntegrand`.
-/

open MeasureTheory Set

namespace Goldbach1745928.V7.Transfer

theorem upperIntegrand_proved : UpperIntegrand := by
  intro F f r m h c hFf hreg hc hs
  have hh := hreg.h_pos
  have hz : ∀ t ∈ m.D, h ≤ m.z t := fun t ht => (hreg.cutoff t ht).1
  have hs1 : ∀ t ∈ m.D, 1 ≤ (m.T t - ∑ i, t i) / m.z t := by
    intro t ht
    have hzt : 0 < m.z t := hh.trans_le (hz t ht)
    rw [le_div_iff₀ hzt]
    nlinarith [hs t ht]
  have hvF : ∀ t ∈ m.D, 0 ≤ Sieve.vF ((m.T t - ∑ i, t i) / m.z t) ∧
      Sieve.vF ((m.T t - ∑ i, t i) / m.z t) ≤ 1 := by
    intro t ht
    have h1 := hs1 t ht
    refine ⟨(Sieve.vf_nonneg (by linarith)).trans (Sieve.vf_lt_vF (by linarith)).le, ?_⟩
    have := Sieve.antitoneOn_vF (mem_Ioi.mpr one_pos) (mem_Ioi.mpr (by linarith)) h1
    rw [Sieve.vF_eq_inv (by norm_num : (1 : ℝ) ≤ 3)] at this
    simpa using this
  have hpos : 0 < h * h ^ r := by positivity
  have hnn : ∀ t ∈ m.D, 0 ≤ termIntegrand Sieve.vF m t := fun t ht =>
    div_nonneg (hvF t ht).1 (hpos.le.trans (term_denom_ge hreg ht))
  have hfin : IsFiniteMeasure (volume.restrict m.D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_D_lt_top hreg⟩
  have hprod : ∀ t ∈ m.D, h ^ r ≤ ∏ i, t i := by
    intro t ht
    have := Finset.prod_le_prod (s := Finset.univ) (f := fun _ => h) (g := t)
      (fun _ _ => hh.le) (fun i _ => ((hreg.mem t ht).2 i).1)
    simpa using this
  refine ⟨?_, hnn, ?_, ?_⟩
  · have hcont : ContinuousOn (termIntegrand Sieve.vF m) (m.D \ m.W) := by
      refine (Sieve.continuousOn_vF.comp ((hreg.T_cont.sub (continuous_finsetSum _
        fun i _ => continuous_apply i).continuousOn).div hreg.z_cont fun t ht =>
          (hh.trans_le (hz t ht.1)).ne') fun t ht => mem_Ioi.mpr
            (zero_lt_one.trans_le (hs1 t ht.1))).div
        (hreg.z_cont.mul (continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn) ?_
      intro t ht
      exact (hpos.trans_le (term_denom_ge hreg ht.1)).ne'
    have hmeas : AEStronglyMeasurable (termIntegrand Sieve.vF m) (volume.restrict m.D) := by
      rw [← Measure.restrict_congr_set (sdiff_null_ae_eq_self hreg.walls_null)]
      exact hcont.aestronglyMeasurable (hreg.measurable.diff hreg.walls_closed.measurableSet)
    refine Integrable.of_bound hmeas (1 / (h * h ^ r))
      ((ae_restrict_iff' hreg.measurable).mpr (Filter.Eventually.of_forall fun t ht => ?_))
    rw [Real.norm_of_nonneg (hnn t ht)]
    unfold termIntegrand
    calc _ ≤ 1 / (m.z t * ∏ i, t i) :=
          div_le_div_of_nonneg_right (hvF t ht).2 (hpos.le.trans (term_denom_ge hreg ht))
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one hpos (term_denom_ge hreg ht)
  · have hhr : 0 < h ^ r := by positivity
    have hcont : ContinuousOn (fun t : Fin r → ℝ => 1 / ∏ i, t i) m.D :=
      continuousOn_const.div (continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn
        fun t ht => (hhr.trans_le (hprod t ht)).ne'
    refine Integrable.of_bound (hcont.aestronglyMeasurable hreg.measurable) (1 / h ^ r)
      ((ae_restrict_iff' hreg.measurable).mpr (Filter.Eventually.of_forall fun t ht => ?_))
    have hp := hhr.trans_le (hprod t ht)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one hhr (hprod t ht)
  · unfold markedDensity
    congr 1
    refine setIntegral_congr_fun hreg.measurable fun t ht => ?_
    show F _ / _ = Sieve.vF _ / _
    rw [hFf.eqOn_vF (mem_Ici.mpr (hs1 t ht))]

end Goldbach1745928.V7.Transfer
