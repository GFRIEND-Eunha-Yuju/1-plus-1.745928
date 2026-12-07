import Goldbach1745928.V7.Transfer.UpperIntStmt

/-!
# Upper certificate (A): grid sums below an integral (proof, by sowon)

`gridIntegralUpper_proved : GridIntegralUpper`.
Each selected grid box has lower corner in `K`, so its entries are `≥ h > 0`; then
`∏ log(b/a) · v_j = ∫_B v_j/∏t ≤ ∫_B g`, and the disjoint boxes lie in `K ⊆ D` with `g ≥ 0`.
-/

open MeasureTheory Set

namespace Goldbach1745928.V7.Transfer

theorem gridBox_a_pos {r M : ℕ} (hM : 0 < M) {K : Set (Fin r → ℝ)} {h : ℝ} (hh : 0 < h)
    (hK : ∀ t ∈ K, ∀ i, h ≤ t i) {j : Fin r → ℕ} (hj : j ∈ gridSel M K) (i : Fin r) :
    0 < (gridBox M j).a i := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hmem : (fun i => (j i : ℝ) / M) ∈ K := gridSel_sub hj fun i =>
    ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hM'.le⟩
  exact hh.trans_le (hK _ hmem i)

theorem gridBox_a_le_b {r M : ℕ} (hM : 0 < M) (j : Fin r → ℕ) (i : Fin r) :
    (gridBox M j).a i ≤ (gridBox M j).b i := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [gridBox]
  exact div_le_div_of_nonneg_right (by linarith) hM'.le

theorem integrableOn_box_inv_prod {r : ℕ} (B : EBox r) (ha : ∀ i, 0 < B.a i) :
    IntegrableOn (fun t : Fin r → ℝ => 1 / ∏ i, t i) B.set := by
  have hsub : B.set ⊆ Set.univ.pi fun i => Icc (B.a i) (B.b i) := fun t ht i _ =>
    ⟨(ht i).1.le, (ht i).2⟩
  refine IntegrableOn.mono_set ?_ hsub
  refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun i => isCompact_Icc) ?_
  refine continuousOn_const.div (continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn
    fun t ht => ?_
  exact Finset.prod_ne_zero_iff.mpr fun i _ => ((ha i).trans_le (ht i trivial).1).ne'

theorem gridIntegralUpper_proved : GridIntegralUpper := by
  intro r K D g h M v hh hM hKD hD _hKc hKh hg hg0 hv
  have hpos := fun j (hj : j ∈ gridSel M K) => gridBox_a_pos hM hh hKh hj
  have hgB : ∀ j ∈ gridSel M K, IntegrableOn g (gridBox M j).set :=
    fun j hj => hg.mono_set ((gridBox_set_sub hM hj).trans hKD)
  -- box-wise bound
  have hbox : ∀ j ∈ gridSel M K,
      (∏ i, Real.log ((gridBox M j).b i / (gridBox M j).a i)) * v j ≤
        ∫ t in (gridBox M j).set, g t := by
    intro j hj
    rw [← integral_box_inv_prod _ (hpos j hj) (gridBox_a_le_b hM j), mul_comm,
      ← integral_const_mul]
    refine setIntegral_mono_on ((integrableOn_box_inv_prod _ (hpos j hj)).const_mul (v j))
      (hgB j hj) (gridBox M j).measurableSet fun t ht => ?_
    have htp : 0 < ∏ i, t i :=
      Finset.prod_pos fun i _ => (hpos j hj i).trans (ht i).1
    rw [mul_one_div, div_le_iff₀ htp]
    exact hv j hj t ht
  refine (Finset.sum_le_sum hbox).trans ?_
  rw [← integral_biUnion_finset _ (fun j _ => (gridBox M j).measurableSet)
    (fun j _ j' _ hne => gridBox_disjoint hM hne) hgB]
  refine setIntegral_mono_set hg ?_ ?_
  · exact (ae_restrict_iff' hD).mpr (Filter.Eventually.of_forall hg0)
  · exact Filter.Eventually.of_forall fun t ht => by
      obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.mp ht
      exact hKD (gridBox_set_sub hM hj htj)

end Goldbach1745928.V7.Transfer
