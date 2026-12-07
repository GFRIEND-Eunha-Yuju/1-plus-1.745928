import Goldbach1745928.V7.Upper.Num.UBox

/-! # The weight `w = 1/(x y z²)` on half boxes (diagonal cells)

For a box symmetric under swapping coordinates `i, j` and `S = box ∩ {t j < t i}`:
if `w ≤ r · w ∘ σ` on `S` (`σ` the swap) and `r ≥ 1`, then `2 ∫⁻_S w ≤ r ∫⁻_box w`. -/

namespace Goldbach1745928.V7.Upper.Num

open Set MeasureTheory ENNReal

/-- The coordinate swap as a measurable equivalence. -/
noncomputable def swapE (i j : Fin 3) : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  MeasurableEquiv.arrowCongr' (Equiv.swap i j) (MeasurableEquiv.refl ℝ)

theorem swapE_apply (i j : Fin 3) (t : Fin 3 → ℝ) (k : Fin 3) :
    swapE i j t k = t (Equiv.swap i j k) := by
  simp [swapE, MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr]

theorem swapE_mp (i j : Fin 3) : MeasurePreserving (swapE i j) volume volume :=
  volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)

theorem two_mul_setLIntegral_le {i j : Fin 3} {S S' Bx : Set (Fin 3 → ℝ)} {w : (Fin 3 → ℝ) → ℝ}
    {r : ℝ} (hS : S = swapE i j ⁻¹' S') (hS' : MeasurableSet S') (hd : Disjoint S S')
    (hsub : S ∪ S' ⊆ Bx) (hw : ∀ t ∈ S, w t ≤ r * w (swapE i j t)) (hr : 1 ≤ r)
    (hSm : MeasurableSet S) :
    2 * ∫⁻ t in S, ENNReal.ofReal (w t) ≤ ENNReal.ofReal r * ∫⁻ t in Bx, ENNReal.ofReal (w t) := by
  have h1 : ∫⁻ t in S, ENNReal.ofReal (w t) ≤ ENNReal.ofReal r * ∫⁻ t in S', ENNReal.ofReal (w t) := by
    have e := (swapE_mp i j).setLIntegral_comp_preimage_emb (swapE i j).measurableEmbedding
      (fun t => ENNReal.ofReal (w t)) S'
    rw [← hS] at e
    rw [← e, ← lintegral_const_mul' _ _ ofReal_ne_top]
    refine setLIntegral_mono' hSm fun t ht => ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (hw t ht)
  have h2 : ∫⁻ t in S, ENNReal.ofReal (w t) ≤ ENNReal.ofReal r * ∫⁻ t in S, ENNReal.ofReal (w t) := by
    conv_lhs => rw [← one_mul (∫⁻ t in S, ENNReal.ofReal (w t))]
    exact mul_le_mul_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr) _
  set I := ∫⁻ t in S, ENNReal.ofReal (w t)
  set I' := ∫⁻ t in S', ENNReal.ofReal (w t)
  calc 2 * I = I + I := two_mul _
    _ ≤ ENNReal.ofReal r * I + ENNReal.ofReal r * I' := add_le_add h2 h1
    _ = ENNReal.ofReal r * ∫⁻ t in S ∪ S', ENNReal.ofReal (w t) := by
        rw [lintegral_union hS' hd, mul_add]
    _ ≤ ENNReal.ofReal r * ∫⁻ t in Bx, ENNReal.ofReal (w t) := by
        gcongr

/-- `∫⁻_box w = L₀ L₁ J₂`. -/
theorem lintegral_wU_box {b : B3} (hb : b.Pos) :
    ∫⁻ t in b.box, ENNReal.ofReal (wU t) =
      ENNReal.ofReal (Real.log ((b.h0 : ℝ) / b.l0) * Real.log ((b.h1 : ℝ) / b.l1) *
        (1 / (b.l2 : ℝ) - 1 / b.h2)) := by
  have hpos : ∀ t ∈ b.box, 0 < t 0 ∧ 0 < t 1 ∧ 0 < t 2 := by
    intro t ht
    obtain ⟨a0, -, a1, -, a2, -⟩ := B3.mem_of_box ht
    obtain ⟨p0, p1, p2, -⟩ := hb
    exact ⟨lt_of_lt_of_le (by exact_mod_cast p0) a0, lt_of_lt_of_le (by exact_mod_cast p1) a1,
      lt_of_lt_of_le (by exact_mod_cast p2) a2⟩
  have heq : EqOn wU (psiU 1 0 0 0) b.box := by
    intro t _; simp [wU, psiU]
  have hint : IntegrableOn wU b.box := by
    have := integrableOn_psiU hb 1 0 0 0
    exact (this.congr_set_ae (B3.cell_ae_eq_box b).symm).congr_fun heq.symm (B3.box_measurable b)
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [setIntegral_congr_fun (B3.box_measurable b) heq,
      ← setIntegral_congr_set (B3.cell_ae_eq_box b), setIntegral_psiU hb]
    ring
  · refine (ae_restrict_iff' (B3.box_measurable b)).2 (Filter.Eventually.of_forall fun t ht => ?_)
    obtain ⟨h0, h1, h2⟩ := hpos t ht
    simp only [Pi.zero_apply, wU]; positivity

end Goldbach1745928.V7.Upper.Num
