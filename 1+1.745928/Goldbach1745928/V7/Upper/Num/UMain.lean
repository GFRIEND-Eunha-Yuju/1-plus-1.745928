import Goldbach1745928.V7.Upper.Num.UTree

/-! # From a checked `U` tree to the bound on `∫_D hU` -/

namespace Goldbach1745928.V7.Upper.Num

open Set MeasureTheory ENNReal Sieve

/-- The root box of the cell trees: `[0, ρ]³`. -/
def R0 : B3 := ⟨0, 0, 0, 19 / 96, 19 / 96, 19 / 96⟩

theorem measurable_psiCap {f g : (Fin 3 → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun t => psiCap (f t) (g t) := by
  unfold psiCap
  exact Measurable.ite (measurableSet_le hg hf) hf measurable_const

theorem measurable_vCap {f : (Fin 3 → ℝ) → ℝ} (hf : Measurable f) :
    Measurable fun t => vCap (f t) := by
  unfold vCap; fun_prop

theorem measurable_T3 : Measurable fun t : Fin 3 → ℝ => T3Cap (t 0) (t 1) (t 2) := by
  have m := fun i : Fin 3 => measurable_pi_apply (X := fun _ : Fin 3 => ℝ) i
  have hw : ∀ a b c : Fin 3, Measurable fun t : Fin 3 → ℝ => wCap (t a) (t b) (t c) := by
    intro a b c
    unfold wCap
    exact measurable_psiCap (by fun_prop) (by fun_prop)
  have hV : Measurable fun t : Fin 3 → ℝ => VCap (t 0) (t 1) (t 2) := by
    unfold VCap
    refine Measurable.max (Measurable.max (Measurable.max (measurable_vCap (m 0))
      (measurable_vCap (m 1))) (Measurable.max (measurable_vCap (by fun_prop))
      (measurable_vCap (by fun_prop)))) (Measurable.max (Measurable.max (hw 0 1 2) (hw 0 2 1))
      (Measurable.max (measurable_psiCap (measurable_vCap (by fun_prop)) (by fun_prop))
        (measurable_psiCap (measurable_vCap (by fun_prop)) (by fun_prop))))
  unfold T3Cap
  exact Measurable.ite (measurableSet_le (m 0) measurable_const) hV (measurable_vCap (m 0))

theorem measurable_hU : Measurable hU := by
  unfold hU
  have hc := continuous_vf.measurable
  refine Measurable.div (Measurable.sub (hc.comp (by fun_prop)) (hc.comp ?_)) (by fun_prop)
  exact (measurable_T3.sub (by fun_prop)).div (measurable_pi_apply 2)

theorem D_sub : threeMarkDomain ⊆ ({t : Fin 3 → ℝ | t 2 ≤ zT} ∩ threeMarkDomain) ∪
    (R0.box ∩ Dp) := by
  intro t hD
  obtain ⟨h2, h21, h10, h0ρ⟩ := hD
  rcases le_or_gt (t 2) zT with h | h
  · left; exact ⟨h, h2, h21, h10, h0ρ⟩
  · right
    refine ⟨ULeaf.box_iff R0 t |>.2 ?_, h, h2, h21, h10, h0ρ⟩
    simp only [zT] at h
    simp only [B3.Mem, R0, ρU] at *
    push_cast
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem integral_hU_le {T : UTree} {q : ℤ} (h : T.chk R0 = some q) :
    ∫ t in threeMarkDomain, hU t ≤ 1 / 10 ^ 9 + (q : ℝ) / 10 ^ 18 := by
  obtain ⟨hq, hT⟩ := UTree.chk_sound T R0 q h
  have hL : ∫⁻ t in threeMarkDomain, ENNReal.ofReal (hU t) ≤
      ENNReal.ofReal (1 / 10 ^ 9 + (q : ℝ) / 10 ^ 18) := by
    calc ∫⁻ t in threeMarkDomain, ENNReal.ofReal (hU t)
        ≤ ∫⁻ t in ({t : Fin 3 → ℝ | t 2 ≤ zT} ∩ threeMarkDomain) ∪ (R0.box ∩ Dp),
            ENNReal.ofReal (hU t) := lintegral_mono_set D_sub
      _ ≤ _ := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (1 / 10 ^ 9) + ENNReal.ofReal ((q : ℝ) / 10 ^ 18) := add_le_add tail_le hT
      _ = _ := (ENNReal.ofReal_add (by norm_num) (by positivity)).symm
  have hnn : 0 ≤ᵐ[volume.restrict threeMarkDomain] hU := by
    refine (ae_restrict_iff' ULeaf.measurableSet_threeMarkDomain).2
      (Filter.Eventually.of_forall fun t ht => ?_)
    obtain ⟨h2, h21, h10, -⟩ := ht
    exact hU_nonneg (h2.trans (h21.trans h10)) (h2.trans h21) h2
  rw [integral_eq_lintegral_of_nonneg_ae hnn measurable_hU.aestronglyMeasurable]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hL)

end Goldbach1745928.V7.Upper.Num
