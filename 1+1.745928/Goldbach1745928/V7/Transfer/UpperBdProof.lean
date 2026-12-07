import Goldbach1745928.V7.Transfer.UpperBdStmt

/-!
# Upper certificate (A): proof of `BdSmall` (sowon, for sowon2)

`SpG_j = ∅` unless `j = 0` or `(j+1) m₀ < n` (`SpG_eq_empty`); `SpG_0 = SmG_0`;
on the fixed finite grid, `resW N (gridBox n idx) ≤ m₀^{-j} + η` eventually (`tendsto_resW`,
`grid_limit_le`); combine with `card_bdry_le`.
-/

open Filter Finset
open scoped Topology Classical

namespace Goldbach1745928.V7.Transfer

open AnalyticNumberTheory.Sieve

theorem cubeSum_ge {j m₀ : ℕ} (k : Fin j) (idx : Fin j → ℕ) (h : ∀ i, m₀ ≤ idx i) :
    ((k : ℕ) + 3 : ℝ) * m₀ ≤ cubeSum k idx := by
  unfold cubeSum
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin j => (i : ℕ) < k), (m₀ : ℝ) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin j => (i : ℕ) < k), (idx i : ℝ) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast h i
  rw [Finset.sum_const, card_filter_lt_fin, nsmul_eq_mul] at h1
  have h2 : (m₀ : ℝ) ≤ idx k := by exact_mod_cast h k
  nlinarith

/-- Outer residual boxes are absent at large rank. -/
theorem SpG_eq_empty {n m₀ : ℕ} (hn : 0 < n) {Z cap : ℝ} (hcap : cap ≤ 1) {j : ℕ} (hj : 1 ≤ j)
    (hjm : ¬ (j + 1) * m₀ < n) : SpG n m₀ Z cap j = ∅ := by
  rw [SpG, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  rintro idx - ⟨hm, -, -, hcube⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨k, hk1, hk2, hev⟩ : ∃ k : ℕ, k < j ∧ j ≤ k + 2 ∧ Even k := by
    rcases Nat.even_or_odd (j - 1) with h | h
    · exact ⟨j - 1, by omega, by omega, h⟩
    · refine ⟨j - 2, by omega, by omega, ?_⟩
      obtain ⟨r, hr⟩ := h
      exact ⟨r, by omega⟩
  have hc := (cubeOKl_ofFn_iff cap _).mp hcube ⟨k, hk1⟩ hev
  rw [cubeSum_lower hn] at hc
  have hge := cubeSum_ge ⟨k, hk1⟩ idx hm
  have hlt : cubeSum ⟨k, hk1⟩ idx < n := by
    have := (div_lt_iff₀ hn').mp (hc.trans_le hcap); linarith
  have : ((j + 1) * m₀ : ℝ) < n := by
    have hk : ((j : ℝ) + 1) ≤ (k : ℝ) + 3 := by exact_mod_cast (show j + 1 ≤ k + 3 by omega)
    have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    nlinarith
  exact hjm (by exact_mod_cast this)

theorem SpG_zero_eq {n m₀ : ℕ} (Z cap : ℝ) : SpG n m₀ Z cap 0 = SmG n m₀ Z cap 0 := by
  unfold SpG SmG
  congr 1
  refine Finset.filter_congr fun idx _ => ?_
  have h1 : ∀ i : Fin 0, False := fun i => i.elim0
  have hc : ∀ (v : Fin 0 → ℝ), cubeOK cap v := fun v k hk _ => by simp at hk
  simp only [hc, and_true]
  exact ⟨fun _ => ⟨fun i => (h1 i).elim, fun a => (h1 a).elim, fun i => (h1 i).elim⟩,
    fun _ => ⟨fun i => (h1 i).elim, fun a => (h1 a).elim, fun i => (h1 i).elim⟩⟩

/-- Eventually every box of the fixed grid has weight `≤ m₀^{-j} + η`. -/
theorem eventually_grid_resW {n m₀ : ℕ} (hn : 0 < n) (hm₀ : 1 ≤ m₀) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ j ∈ range (n + 1), ∀ idx ∈ idxSet n j, (∀ i, m₀ ≤ idx i) →
      resW N (goldbachNu : ℕ → ℝ) (gridBox n idx) ≤ (1 / (m₀ : ℝ)) ^ j + η := by
  rw [Filter.eventually_all_finset]
  intro j _
  rw [Filter.eventually_all_finset]
  intro idx hidx
  by_cases hm : ∀ i, m₀ ≤ idx i
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt : ∀ i, idx i < n := fun i => by
      have := Fintype.mem_piFinset.mp hidx i; simpa using this
    have hb : ∀ i, (gridBox n idx).b i ≤ 1 := fun i => by
      simp only [gridBox]
      rw [div_le_one hn']
      exact_mod_cast hlt i
    have ha : ∀ i, 0 < (gridBox n idx).a i ∧ (gridBox n idx).a i ≤ (gridBox n idx).b i :=
      fun i => by
        simp only [gridBox]
        have : (0 : ℝ) < idx i := by exact_mod_cast (show 0 < idx i by have := hm i; omega)
        exact ⟨by positivity, div_le_div_of_nonneg_right (by linarith) hn'.le⟩
    have ht := tendsto_resW (gridBox n idx) hb ha
    have hl := grid_limit_le hn hm₀ idx hm
    filter_upwards [(ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη)))] with N hN _
    linarith
  · exact Eventually.of_forall fun _ h => absurd h hm

theorem bdSmall_proved : BdSmall := by
  intro n m₀ hn hm₀ η hη
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (eventually_grid_resW hn hm₀ hη)
  refine ⟨N₀, fun N hN Z cap hcap => ?_⟩
  have hgrid := hN₀ N hN
  unfold bdMass
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun j hj => ?_
  split_ifs with hjm
  · have hcard := card_bdry_le hn Z cap j (m₀ := m₀)
    have hpos : 0 ≤ (1 / (m₀ : ℝ)) ^ j + η := by positivity
    calc ∑ B ∈ SpG n m₀ Z cap j \ SmG n m₀ Z cap j, resW N (goldbachNu : ℕ → ℝ) B
        ≤ ∑ B ∈ SpG n m₀ Z cap j \ SmG n m₀ Z cap j, ((1 / (m₀ : ℝ)) ^ j + η) := by
          refine Finset.sum_le_sum fun B hB => ?_
          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hB).1
          have hf := Finset.mem_filter.mp hidx
          exact hgrid j hj idx hf.1 hf.2.1
      _ = ((SpG n m₀ Z cap j \ SmG n m₀ Z cap j).card : ℝ) * ((1 / (m₀ : ℝ)) ^ j + η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hpos
          exact_mod_cast hcard
  · rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [SpG_zero_eq, Finset.sdiff_self, Finset.sum_empty]
    · rw [SpG_eq_empty hn hcap hj1 hjm, Finset.empty_sdiff, Finset.sum_empty]

end Goldbach1745928.V7.Transfer
