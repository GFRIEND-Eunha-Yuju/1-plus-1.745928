import Mathlib

/-!
# Inner approximation of open sets by compact sets with null frontier

`exists_inner_compact_null_frontier`: an open set `U ⊆ ℝ^r` of finite measure contains,
for every `ε > 0`, a finite union `K` of closed sup-norm balls with `vol(U \ K) < ε`;
`K` is compact with null frontier.
-/

open MeasureTheory Metric

namespace Goldbach1745928.V7.Transfer

theorem frontier_closedBall_null {r : ℕ} (x : Fin r → ℝ) {ε : ℝ} (hε : 0 < ε) :
    volume (frontier (closedBall x ε)) = 0 := by
  have hsub : frontier (closedBall x ε) ⊆ closedBall x ε \ ball x ε := by
    intro y hy
    refine ⟨isClosed_closedBall.frontier_subset hy, fun hb => hy.2 ?_⟩
    exact interior_maximal ball_subset_closedBall isOpen_ball hb
  refine measure_mono_null hsub ?_
  rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
    (measure_ball_lt_top).ne, Real.volume_pi_closedBall x hε.le, Real.volume_pi_ball x hε,
    tsub_self]

theorem frontier_biUnion_null {ι : Type*} {r : ℕ} (s : Finset ι) (S : ι → Set (Fin r → ℝ))
    (h : ∀ i ∈ s, volume (frontier (S i)) = 0) :
    volume (frontier (⋃ i ∈ s, S i)) = 0 := by
  have hsub : frontier (⋃ i ∈ s, S i) ⊆ ⋃ i ∈ s, frontier (S i) := by
    intro y hy
    have hc := hy.1
    rw [Finset.closure_biUnion] at hc
    simp only [Set.mem_iUnion] at hc ⊢
    obtain ⟨i, hi, hyi⟩ := hc
    refine ⟨i, hi, hyi, fun hint => hy.2 ?_⟩
    exact interior_mono (Set.subset_biUnion_of_mem (u := S) hi) hint
  exact measure_mono_null hsub ((measure_biUnion_null_iff s.countable_toSet).mpr h)

theorem exists_inner_compact_null_frontier {r : ℕ} {U : Set (Fin r → ℝ)} (hU : IsOpen U)
    (hUf : volume U ≠ ⊤) {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ K ⊆ U, IsCompact K ∧ volume (frontier K) = 0 ∧ volume (U \ K) < ε := by
  obtain ⟨C, hCU, hC, hlt⟩ := hU.measurableSet.exists_isCompact_lt_add hUf hε
  obtain ⟨δ, hδ, hth⟩ := hC.exists_cthickening_subset_open hU hCU
  obtain ⟨t, htC, hcov⟩ := hC.elim_nhds_subcover (fun x => ball x δ)
    fun x _ => ball_mem_nhds x hδ
  refine ⟨⋃ x ∈ t, closedBall x δ, ?_, ?_, ?_, ?_⟩
  · refine Set.iUnion₂_subset fun x hx => ?_
    exact (closedBall_subset_cthickening (htC x hx) δ).trans hth
  · exact t.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  · exact frontier_biUnion_null t _ fun x _ => frontier_closedBall_null x hδ
  · have hCK : C ⊆ ⋃ x ∈ t, closedBall x δ := hcov.trans
      (Set.iUnion₂_mono fun _ _ => ball_subset_closedBall)
    calc volume (U \ ⋃ x ∈ t, closedBall x δ) ≤ volume (U \ C) :=
          measure_mono (Set.sdiff_subset_sdiff_right hCK)
      _ = volume U - volume C :=
          measure_sdiff hCU hC.measurableSet.nullMeasurableSet hC.measure_lt_top.ne
      _ < ε := ENNReal.sub_lt_of_lt_add (measure_mono hCU) (by rwa [add_comm])

end Goldbach1745928.V7.Transfer
