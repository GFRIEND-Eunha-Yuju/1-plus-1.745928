import Goldbach1745928.V7.Transfer.LowerFLBox

/-!
# Fundamental-lemma certificate: grid boxes inside a compact piece

* `integral_box_inv_prod`: `∫_{(a,b]} dt/∏t = ∏ log(b_i/a_i)` for `0 < a ≤ b`.
* `exists_grid_boxes`: a compact `K ⊆ (0,1]^r` with null frontier contains finitely many
  disjoint boxes `(j/n, (j+1)/n]` whose closed `1/n`-enlargements lie in `K`, covering
  all of `K` up to measure `ε`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal Classical

namespace Goldbach1745928.V7.Transfer

theorem EBox.set_eq_pi {r : ℕ} (B : EBox r) : B.set = Set.univ.pi fun i => Ioc (B.a i) (B.b i) := by
  ext t; simp [EBox.set, Set.mem_pi]

theorem EBox.measurableSet {r : ℕ} (B : EBox r) : MeasurableSet B.set := by
  rw [B.set_eq_pi]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- `∫_{(a,b]} ∏ 1/t_i = ∏ log(b_i/a_i)`. -/
theorem integral_box_inv_prod {r : ℕ} (B : EBox r) (ha : ∀ i, 0 < B.a i)
    (hab : ∀ i, B.a i ≤ B.b i) :
    ∫ t in B.set, (1 / ∏ i, t i) = ∏ i, Real.log (B.b i / B.a i) := by
  rw [B.set_eq_pi, volume_pi, Measure.restrict_pi_pi]
  have : (fun t : Fin r → ℝ => 1 / ∏ i, t i) = fun t => ∏ i, (fun (_ : Fin r) (x : ℝ) => 1 / x) i (t i) := by
    funext t; simp [Finset.prod_inv_distrib]
  rw [this, integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_of_le (hab i), integral_one_div_of_pos (ha i)
    ((ha i).trans_le (hab i))]

/-- The grid box `∏ (j_i/n, (j_i+1)/n]`. -/
noncomputable def gridBox {r : ℕ} (n : ℕ) (j : Fin r → ℕ) : EBox r :=
  ⟨fun i => j i / n, fun i => (j i + 1) / n⟩

/-- Grid boxes whose closed enlargement `∏ [j_i/n, (j_i+2)/n]` lies in `K`. -/
noncomputable def gridSel {r : ℕ} (n : ℕ) (K : Set (Fin r → ℝ)) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range n).filter fun j =>
    ∀ t : Fin r → ℝ, (∀ i, (j i : ℝ) / n ≤ t i ∧ t i ≤ ((j i : ℝ) + 2) / n) → t ∈ K

theorem gridBox_disjoint {r n : ℕ} (hn : 0 < n) {j j' : Fin r → ℕ} (h : j ≠ j') :
    Disjoint (gridBox n j).set (gridBox n j').set := by
  refine Set.disjoint_left.mpr fun t h1 h2 => h (funext fun i => ?_)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨a1, b1⟩ := h1 i
  obtain ⟨a2, b2⟩ := h2 i
  simp only [gridBox] at a1 b1 a2 b2
  rw [div_lt_iff₀ hn'] at a1 a2
  rw [le_div_iff₀ hn'] at b1 b2
  have c1 : (j i : ℝ) < j' i + 1 := by linarith
  have c2 : (j' i : ℝ) < j i + 1 := by linarith
  have d1 : j i < j' i + 1 := by exact_mod_cast c1
  have d2 : j' i < j i + 1 := by exact_mod_cast c2
  omega

/-- A point of `(0,1]^r` whose `2/n`-ball lies in `K` is in a selected grid box. -/
theorem mem_gridSel_cover {r n : ℕ} (hn : 0 < n) {K : Set (Fin r → ℝ)} {x : Fin r → ℝ}
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1) (hball : closedBall x (2 / n) ⊆ K) :
    ∃ j ∈ gridSel n K, x ∈ (gridBox n j).set := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set j : Fin r → ℕ := fun i => ⌈(n : ℝ) * x i⌉₊ - 1
  have hc1 : ∀ i, 1 ≤ ⌈(n : ℝ) * x i⌉₊ := fun i =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hn' (hx i).1)).ne'
  have hj1 : ∀ i, ((j i : ℝ) + 1) = ⌈(n : ℝ) * x i⌉₊ := fun i => by
    simp only [j]; rw [Nat.cast_sub (hc1 i), Nat.cast_one]; ring
  have hlo : ∀ i, (j i : ℝ) < n * x i := fun i => by
    have := Nat.ceil_lt_add_one (mul_pos hn' (hx i).1).le; linarith [hj1 i]
  have hhi : ∀ i, (n : ℝ) * x i ≤ j i + 1 := fun i => by rw [hj1 i]; exact Nat.le_ceil _
  refine ⟨j, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, fun t ht => ?_⟩,
    fun i => ⟨?_, ?_⟩⟩
  · have : ⌈(n : ℝ) * x i⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith [(hx i).2])
    exact Finset.mem_range.mpr (by simp only [j]; omega)
  · refine hball (mem_closedBall.mpr ((dist_pi_le_iff (by positivity)).mpr fun i => ?_))
    obtain ⟨t1, t2⟩ := ht i
    rw [div_le_iff₀ hn'] at t1
    rw [le_div_iff₀ hn'] at t2
    rw [Real.dist_eq]
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;> rw [le_div_iff₀ hn'] <;> nlinarith [hlo i, hhi i]
  · show (j i : ℝ) / n < x i
    rw [div_lt_iff₀ hn']; linarith [hlo i]
  · show x i ≤ ((j i : ℝ) + 1) / n
    rw [le_div_iff₀ hn']; linarith [hhi i]

/-- **Grid inner approximation**: the selected grid boxes cover `K` up to measure `ε`. -/
theorem exists_grid_boxes_of_compl {r : ℕ} {K : Set (Fin r → ℝ)} (hK : IsCompact K)
    (hKf : volume (frontier K) = 0) (hK01 : ∀ t ∈ K, ∀ i, 0 < t i ∧ t i ≤ 1)
    (hKc : (Kᶜ).Nonempty) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ volume (K \ ⋃ j ∈ gridSel n K, (gridBox n j).set) < ε := by
  set E : ℕ → Set (Fin r → ℝ) := fun m => {x | 3 / ((m : ℝ) + 1) < infDist x Kᶜ}
  set F : ℕ → Set (Fin r → ℝ) := fun m => K \ E m
  have hEo : ∀ m, IsOpen (E m) := fun m => isOpen_lt continuous_const (continuous_infDist_pt _)
  have hFm : Antitone F := by
    intro m m' hmm' x hx
    refine ⟨hx.1, fun hE => hx.2 ?_⟩
    have hE' : 3 / ((m : ℝ) + 1) < infDist x Kᶜ := hE
    show 3 / ((m' : ℝ) + 1) < infDist x Kᶜ
    have : 3 / ((m' : ℝ) + 1) ≤ 3 / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ m' + 1))
    exact lt_of_le_of_lt this hE'
  have hFmeas : ∀ m, NullMeasurableSet (F m) volume := fun m =>
    (hK.isClosed.measurableSet.diff (hEo m).measurableSet).nullMeasurableSet
  have hFfin : ∃ m, volume (F m) ≠ ∞ := ⟨0, ((measure_mono Set.sdiff_subset).trans_lt hK.measure_lt_top).ne⟩
  have hInter : volume (⋂ m, F m) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hKf
    have hxK : x ∈ K := (Set.mem_iInter.mp hx 0).1
    have h0 : infDist x Kᶜ = 0 := by
      by_contra hne
      have hpos : 0 < infDist x Kᶜ := lt_of_le_of_ne infDist_nonneg (Ne.symm hne)
      obtain ⟨m, hm⟩ := exists_nat_gt (3 / infDist x Kᶜ)
      have : 3 / ((m : ℝ) + 1) < infDist x Kᶜ := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hpos] at hm
        nlinarith
      exact (Set.mem_iInter.mp hx m).2 this
    have hcl : x ∈ closure Kᶜ := (mem_closure_iff_infDist_zero hKc).mpr h0
    refine ⟨subset_closure hxK, fun hint => ?_⟩
    rw [closure_compl] at hcl
    exact hcl hint
  have ht := tendsto_measure_iInter_atTop hFmeas hFm hFfin
  rw [hInter] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨m + 1, Nat.succ_pos m, lt_of_le_of_lt (measure_mono fun x hx => ?_) hm⟩
  refine ⟨hx.1, fun hE => hx.2 ?_⟩
  have hE' : 3 / ((m : ℝ) + 1) < infDist x Kᶜ := hE
  have hball : closedBall x (2 / ((m + 1 : ℕ) : ℝ)) ⊆ K := by
    intro t ht'
    by_contra htK
    have h1 := infDist_le_dist_of_mem (x := x) (show t ∈ Kᶜ from htK)
    rw [dist_comm] at h1
    have h2 := mem_closedBall.mp ht'
    push_cast at h2
    have : 2 / ((m : ℝ) + 1) < 3 / ((m : ℝ) + 1) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  obtain ⟨j, hj, hxj⟩ := mem_gridSel_cover (Nat.succ_pos m) (hK01 x hx.1) hball
  exact Set.mem_biUnion hj hxj

theorem exists_grid_boxes {r : ℕ} {K : Set (Fin r → ℝ)} (hK : IsCompact K)
    (hKf : volume (frontier K) = 0) (hK01 : ∀ t ∈ K, ∀ i, 0 < t i ∧ t i ≤ 1)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ volume (K \ ⋃ j ∈ gridSel n K, (gridBox n j).set) < ε := by
  by_cases hKc : (Kᶜ).Nonempty
  · exact exists_grid_boxes_of_compl hK hKf hK01 hKc hε
  · refine ⟨1, one_pos, ?_⟩
    have : K \ ⋃ j ∈ gridSel 1 K, (gridBox 1 j).set = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => hx.2 ?_
      obtain ⟨j, hj, hxj⟩ := mem_gridSel_cover one_pos (hK01 x hx.1)
        (fun t _ => by by_contra h; exact hKc ⟨t, h⟩)
      exact Set.mem_biUnion hj hxj
    rw [this, measure_empty]; exact hε

theorem gridSel_sub {r n : ℕ} {K : Set (Fin r → ℝ)} {j : Fin r → ℕ} (hj : j ∈ gridSel n K)
    {t : Fin r → ℝ} (ht : ∀ i, (j i : ℝ) / n ≤ t i ∧ t i ≤ ((j i : ℝ) + 2) / n) : t ∈ K :=
  (Finset.mem_filter.mp hj).2 t ht

theorem gridSel_lt {r n : ℕ} {K : Set (Fin r → ℝ)} {j : Fin r → ℕ} (hj : j ∈ gridSel n K)
    (i : Fin r) : j i < n :=
  Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hj).1 i)

theorem gridBox_set_sub {r n : ℕ} (hn : 0 < n) {K : Set (Fin r → ℝ)} {j : Fin r → ℕ}
    (hj : j ∈ gridSel n K) : (gridBox n j).set ⊆ K := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro t ht
  refine gridSel_sub hj fun i => ⟨(ht i).1.le, (ht i).2.trans ?_⟩
  exact div_le_div_of_nonneg_right (by linarith) hn'.le

end Goldbach1745928.V7.Transfer
