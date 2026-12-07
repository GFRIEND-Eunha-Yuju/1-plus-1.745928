import Goldbach1745928.V7.Weight.BuchstabRGChain

/-!
# `rootG3` ≥ the grid integral of `rgKf` (eunha2)
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set Finset

theorem iv_le_set {f g : ℝ → ℝ} {p q : ℝ} {S : Set ℝ} (hpq : p ≤ q) (hS : MeasurableSet S)
    (hf : IntervalIntegrable f volume p q) (hg : IntegrableOn g S) (hg0 : ∀ t ∈ S, 0 ≤ g t)
    (hfg : ∀ t ∈ Ioo p q, f t ≤ S.indicator g t) : ∫ t in p..q, f t ≤ ∫ t in S, g t := by
  rw [intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo]
  have hi : IntegrableOn (S.indicator g) (Ioo p q) :=
    ((integrable_indicator_iff hS).2 hg).integrableOn
  have hf' : IntegrableOn f (Ioo p q) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).1 hf).mono_set Ioo_subset_Ioc_self
  refine (setIntegral_mono_on hf' hi measurableSet_Ioo hfg).trans ?_
  rw [setIntegral_indicator hS]
  exact setIntegral_mono_set hg (ae_restrict_of_forall_mem hS hg0)
    (Filter.Eventually.of_forall fun t ht => ht.2)

theorem rootK3_nonneg' {x y u : ℝ} (hu : u ∈ Ico hRoot y) (hyx : y < x) : 0 ≤ rootK3 x y u := by
  have hu0 : 0 < u := hRoot_pos.trans_le hu.1
  have hy0 : 0 < y := hu0.trans hu.2
  have hx0 : 0 < x := hy0.trans hyx
  unfold rootK3
  split_ifs
  · refine div_nonneg (sub_nonneg.mpr (pU_anti (div_le_div_of_nonneg_right ?_ hu0.le)))
      (by positivity)
    linarith [level3_ge_level2 x y u]
  · exact le_rfl

theorem rrE_nonneg {x y : ℝ} (hyx : y < x) : 0 ≤ rrE x y :=
  setIntegral_nonneg measurableSet_Ico fun _u hu => rootK3_nonneg' hu hyx

theorem rg_u_le {x y c d : ℝ} (hcd : c ≤ d) :
    ∫ u in c..d, rgKf x y u ≤ (Ico hRoot x).indicator (rrE x) y := by
  by_cases h : hRoot ≤ y ∧ y < x
  · rw [indicator_of_mem (show y ∈ Ico hRoot x from ⟨h.1, h.2⟩)]
    refine iv_le_set hcd measurableSet_Ico (rgK_intU x y _ _) ?_
      (fun u hu => rootK3_nonneg' hu h.2) fun u _ => ?_
    · exact intIco (meas_rootK3 measurable_const measurable_const measurable_id)
        fun u hu => bnd_rootK3 (h.1.trans h.2.le) h.1 hu.1
    · unfold rgKf
      by_cases hu : u ∈ Ico hRoot y
      · rw [indicator_of_mem hu, if_pos ⟨h.1, h.2, hu.1, hu.2⟩]
      · rw [indicator_of_notMem hu, if_neg fun h' => hu ⟨h'.2.2.1, h'.2.2.2⟩]
  · have e : ∀ u, rgKf x y u = 0 := fun u => by
      unfold rgKf; rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩]
    simp only [e, intervalIntegral.integral_zero]
    by_cases hy : y ∈ Ico hRoot x
    · rw [indicator_of_mem hy]; exact rrE_nonneg hy.2
    · rw [indicator_of_notMem hy]

theorem rootG3_ge_grid {z a b c d p q : ℝ} (hz1 : z ≤ 31 / 200) (ha : hRoot ≤ a) (hab : a ≤ b)
    (hb : b ≤ z) (hcd : c ≤ d) (hpq : p ≤ q) :
    4 * ∫ x in a..b, ∫ y in c..d, ∫ u in p..q, rgKf x y u ≤ rootG3 z := by
  unfold rootG3
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hx1 : ∀ x ∈ Ico hRoot z, x ≤ hRoot + 1 := fun x hx => by
    have := hx.2; unfold hRoot at *; linarith
  refine iv_le_set hab measurableSet_Ico (rgK_intX hpq hcd _ _) ?_ ?_ fun x hx => ?_
  · refine intIco (meas_int2 meas_rrE) (K := rootKc) fun x hx => ?_
    exact absIco (hx1 x hx) fun y hy => bnd_rrE (hy.1.trans hy.2.le) (by linarith [hx1 x hx, hy.2])
  · exact fun x _ => setIntegral_nonneg measurableSet_Ico fun y hy => rrE_nonneg hy.2
  · have hxS : x ∈ Ico hRoot z := ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩
    rw [indicator_of_mem hxS]
    refine iv_le_set hcd measurableSet_Ico (rgK_intY x hpq _ _) ?_
      (fun y hy => rrE_nonneg hy.2) fun y _ => rg_u_le hpq
    exact intIco meas_rrE.of_uncurry_left fun y hy =>
      bnd_rrE (hy.1.trans hy.2.le) (by linarith [hx1 x hxS, hy.2])

end Goldbach1745928.V7.Weight
