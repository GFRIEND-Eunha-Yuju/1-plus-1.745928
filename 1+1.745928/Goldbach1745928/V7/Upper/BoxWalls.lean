import Goldbach1745928.V7.Upper.BoxWallsA

/-!
# V7 §4: walls, continuity and null frontiers for the four-mark terms

* `W3`: the activation walls of `T₃` (zero sets of the four gaps and `t₁ = μ`),
  closed and null; `T₃` is continuous off `W3`.
* `expandSet ε` has its frontier in the grid hyperplanes; the domains of the
  six marked terms are measurable with null frontier.
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

/-- The activation walls of `T₃`. -/
def W3 : Set (Fin 3 → ℝ) :=
  {t | gapW1 t = 0} ∪ {t | gapW2 t = 0} ∪ {t | gap13 t = 0} ∪ {t | gap23 t = 0} ∪ {t | t 0 = μU}

theorem w_continuous_vCap : Continuous vCap := by unfold vCap; fun_prop

theorem w_continuous_gapW1 : Continuous gapW1 := by unfold gapW1; fun_prop
theorem w_continuous_gapW2 : Continuous gapW2 := by unfold gapW2; fun_prop
theorem w_continuous_gap13 : Continuous gap13 :=
  (w_continuous_vCap.comp (by fun_prop)).sub (by fun_prop)
theorem w_continuous_gap23 : Continuous gap23 :=
  (w_continuous_vCap.comp (by fun_prop)).sub (by fun_prop)

theorem isClosed_W3 : IsClosed W3 :=
  ((((isClosed_eq w_continuous_gapW1 continuous_const).union
    (isClosed_eq w_continuous_gapW2 continuous_const)).union
    (isClosed_eq w_continuous_gap13 continuous_const)).union
    (isClosed_eq w_continuous_gap23 continuous_const)).union
    (isClosed_eq (continuous_apply 0) continuous_const)

theorem w_null_gapW1 : volume {t | gapW1 t = 0} = 0 := by
  refine w_null_cover3 (-1/2) 0 (-34/107) (66/107 - 1/2) (-1/2) 0 (-3/8) (153/256 - 1/2)
    (-1/2) (-2) 0 (1/2) (by norm_num) (by norm_num) (by norm_num) fun t ht => ?_
  simp only [Set.mem_ofPred_eq, gapW1] at ht
  rcases min_choice (min ((66 - 34 * t 2) / 107) (153 / 256 - 3 * t 2 / 8)) (1 - 2 * t 1) with h | h <;>
    rw [h] at ht
  · rcases min_choice ((66 - 34 * t 2) / 107) (153 / 256 - 3 * t 2 / 8) with h' | h' <;> rw [h'] at ht
    · left; linarith
    · right; left; linarith
  · right; right; linarith

theorem w_null_gapW2 : volume {t | gapW2 t = 0} = 0 := by
  refine w_null_cover3 (-1/2) (-34/107) 0 (66/107 - 1/2) (-1/2) (-3/8) 0 (153/256 - 1/2)
    (-1/2) 0 (-2) (1/2) (by norm_num) (by norm_num) (by norm_num) fun t ht => ?_
  simp only [Set.mem_ofPred_eq, gapW2] at ht
  rcases min_choice (min ((66 - 34 * t 1) / 107) (153 / 256 - 3 * t 1 / 8)) (1 - 2 * t 2) with h | h <;>
    rw [h] at ht
  · rcases min_choice ((66 - 34 * t 1) / 107) (153 / 256 - 3 * t 1 / 8) with h' | h' <;> rw [h'] at ht
    · left; linarith
    · right; left; linarith
  · right; right; linarith

theorem w_null_gap13 : volume {t | gap13 t = 0} = 0 := by
  refine w_null_cover3 (-1/2) (-2) (-1/2) (1/2) (-34/39 - 1) (-2) (-34/39 - 1) (32/39)
    (-5/2) (-2) (-5/2) (57/64) (by norm_num) (by norm_num) (by norm_num) fun t ht => ?_
  simp only [Set.mem_ofPred_eq, gap13, vCap] at ht
  rcases min_choice (min ((1 + (t 0 + t 2)) / 2) ((32 - 34 * (t 0 + t 2)) / 39))
    (57 / 64 - 3 * (t 0 + t 2) / 2) with h | h <;> rw [h] at ht
  · rcases min_choice ((1 + (t 0 + t 2)) / 2) ((32 - 34 * (t 0 + t 2)) / 39) with h' | h' <;>
      rw [h'] at ht
    · left; linarith
    · right; left; linarith
  · right; right; linarith

theorem w_null_gap23 : volume {t | gap23 t = 0} = 0 := by
  refine w_null_cover3 (-2) (-1/2) (-1/2) (1/2) (-2) (-34/39 - 1) (-34/39 - 1) (32/39)
    (-2) (-5/2) (-5/2) (57/64) (by norm_num) (by norm_num) (by norm_num) fun t ht => ?_
  simp only [Set.mem_ofPred_eq, gap23, vCap] at ht
  rcases min_choice (min ((1 + (t 1 + t 2)) / 2) ((32 - 34 * (t 1 + t 2)) / 39))
    (57 / 64 - 3 * (t 1 + t 2) / 2) with h | h <;> rw [h] at ht
  · rcases min_choice ((1 + (t 1 + t 2)) / 2) ((32 - 34 * (t 1 + t 2)) / 39) with h' | h' <;>
      rw [h'] at ht
    · left; linarith
    · right; left; linarith
  · right; right; linarith

theorem volume_W3 : volume W3 = 0 :=
  measure_union_null (measure_union_null (measure_union_null (measure_union_null w_null_gapW1
    w_null_gapW2) w_null_gap13) w_null_gap23) (w_volume_coord 0 μU)

theorem w_not_W3 {t : Fin 3 → ℝ} (ht : t ∉ W3) :
    gapW1 t ≠ 0 ∧ gapW2 t ≠ 0 ∧ gap13 t ≠ 0 ∧ gap23 t ≠ 0 ∧ t 0 ≠ μU := by
  simp only [W3, mem_union, Set.mem_ofPred_eq, not_or] at ht
  exact ⟨ht.1.1.1.1, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩

theorem w_continuousAt_VCap {t : Fin 3 → ℝ} (ht : t ∉ W3) :
    ContinuousAt (fun s : Fin 3 → ℝ => VCap (s 0) (s 1) (s 2)) t := by
  obtain ⟨h1, h2, h3, h4, -⟩ := w_not_W3 ht
  unfold VCap wCap
  have cv : ∀ g : (Fin 3 → ℝ) → ℝ, Continuous g → ContinuousAt (fun s => vCap (g s)) t :=
    fun g hg => (w_continuous_vCap.comp hg).continuousAt
  have cm : ∀ {f g : (Fin 3 → ℝ) → ℝ}, ContinuousAt f t → ContinuousAt g t →
      ContinuousAt (fun s => max (f s) (g s)) t := fun hf hg => Filter.Tendsto.max hf hg
  refine cm (cm (cm ?_ ?_) (cm ?_ ?_)) (cm (cm ?_ ?_) (cm ?_ ?_))
  · exact cv _ (by fun_prop)
  · exact cv _ (by fun_prop)
  · exact cv _ (by fun_prop)
  · exact cv _ (by fun_prop)
  · exact w_continuousAt_psiCap (Continuous.continuousAt (by fun_prop))
      (Continuous.continuousAt (by fun_prop)) (sub_ne_zero.mp h1)
  · exact w_continuousAt_psiCap (Continuous.continuousAt (by fun_prop))
      (Continuous.continuousAt (by fun_prop)) (sub_ne_zero.mp h2)
  · exact w_continuousAt_psiCap (cv _ (by fun_prop))
      (Continuous.continuousAt (by fun_prop)) (sub_ne_zero.mp h3)
  · exact w_continuousAt_psiCap (cv _ (by fun_prop))
      (Continuous.continuousAt (by fun_prop)) (sub_ne_zero.mp h4)

theorem continuousAt_T3v {t : Fin 3 → ℝ} (ht : t ∉ W3) : ContinuousAt T3v t := by
  obtain ⟨-, -, -, -, h5⟩ := w_not_W3 ht
  rcases h5.lt_or_gt with h | h
  · refine (w_continuousAt_VCap ht).congr ?_
    filter_upwards [(continuous_apply 0).continuousAt.eventually_lt continuousAt_const h]
      with s hs
    simp only [T3v, T3Cap, if_pos hs.le]
  · refine (w_continuous_vCap.comp (continuous_apply 0)).continuousAt.congr ?_
    filter_upwards [continuousAt_const.eventually_lt (continuous_apply 0).continuousAt h]
      with s hs
    simp only [T3v, T3Cap, if_neg (not_le.mpr hs), Function.comp]

theorem wallSlack_disjoint {ε : ℝ} (hε : 0 < ε) : wallSlack ε ⊆ W3ᶜ := by
  rintro t ⟨h1, h2, h3, h4, h5⟩ hW
  simp only [W3, mem_union, Set.mem_ofPred_eq] at hW
  rcases hW with ((((h | h) | h) | h) | h)
  · rw [h] at h1; simp at h1; linarith
  · rw [h] at h2; simp at h2; linarith
  · rw [h] at h3; simp at h3; linarith
  · rw [h] at h4; simp at h4; linarith
  · rw [h] at h5; simp at h5; linarith

theorem w_measurable_T3v : Measurable T3v := by
  have mpsi : ∀ A B : (Fin 3 → ℝ) → ℝ, Measurable A → Measurable B →
      Measurable (fun s => psiCap (A s) (B s)) := fun A B hA hB =>
    Measurable.ite (measurableSet_le hB hA) hA measurable_const
  have mv : ∀ g : (Fin 3 → ℝ) → ℝ, Measurable g → Measurable (fun s => vCap (g s)) :=
    fun g hg => w_continuous_vCap.measurable.comp hg
  have hV : Measurable (fun s : Fin 3 → ℝ => VCap (s 0) (s 1) (s 2)) := by
    unfold VCap wCap
    refine Measurable.max (Measurable.max (Measurable.max ?_ ?_) (Measurable.max ?_ ?_))
      (Measurable.max (Measurable.max ?_ ?_) (Measurable.max ?_ ?_))
    · exact mv _ (by fun_prop)
    · exact mv _ (by fun_prop)
    · exact mv _ (by fun_prop)
    · exact mv _ (by fun_prop)
    · exact mpsi _ _ (Continuous.measurable (by fun_prop)) (by fun_prop)
    · exact mpsi _ _ (Continuous.measurable (by fun_prop)) (by fun_prop)
    · exact mpsi _ _ (mv _ (by fun_prop)) (by fun_prop)
    · exact mpsi _ _ (mv _ (by fun_prop)) (by fun_prop)
  exact Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const) hV
    (mv _ (measurable_pi_apply 0))

/-- Points strictly inside the expansion region and off the walls lie in
`expandSet ε` for all small `ε`. -/
theorem mem_expandSet_of_lt {t : Fin 3 → ℝ} (hT : t 0 + t 1 + 3 * t 2 < T3v t) (ht : t ∉ W3) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → t ∈ expandSet ε := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := w_not_W3 ht
  set m := min (min (min (T3v t - (t 0 + t 1 + 3 * t 2)) |gapW1 t|) (min |gapW2 t| |gap13 t|))
    (min |gap23 t| |t 0 - μU|) with hm
  have hm0 : 0 < m := by
    have := sub_pos.mpr hT
    simp only [hm, lt_min_iff, abs_pos, sub_ne_zero]
    exact ⟨⟨⟨this, h1⟩, h2, h3⟩, h4, h5⟩
  have ev : ∀ F : (Fin 3 → ℝ) → ℝ, ContinuousAt F t → m ≤ F t → ∀ᶠ s in 𝓝 t, m / 2 < F s :=
    fun F hF hle => hF.eventually (lt_mem_nhds (by linarith))
  have cT : ContinuousAt (fun s => T3v s - (s 0 + s 1 + 3 * s 2)) t :=
    (continuousAt_T3v ht).sub (Continuous.continuousAt (by fun_prop))
  have E := (ev _ cT (by simp [hm])).and <|
    (ev _ (w_continuous_gapW1.abs.continuousAt) (by simp [hm])).and <|
    (ev _ (w_continuous_gapW2.abs.continuousAt) (by simp [hm])).and <|
    (ev _ (w_continuous_gap13.abs.continuousAt) (by simp [hm])).and <|
    (ev _ (w_continuous_gap23.abs.continuousAt) (by simp [hm])).and
    (ev (fun s => |s 0 - μU|) (Continuous.continuousAt (by fun_prop)) (by simp [hm]))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp E
  refine ⟨min (m / 2) (r / 2), lt_min (by linarith) (by linarith), fun ε hε hε0 => ⟨hε, ?_⟩⟩
  intro s hs
  have hd : dist s t < r := by
    refine lt_of_le_of_lt ((dist_pi_le_iff hε.le).mpr fun i => ?_)
      (lt_of_le_of_lt (hε0.trans (min_le_right _ _)) (by linarith))
    have a1 := hs.1 i; have a2 := hs.2 i
    have b1 := (mem_cellOf hε t).1 i; have b2 := (mem_cellOf hε t).2 i
    simp only at a1 a2 b1 b2
    rw [Real.dist_eq, abs_le]; constructor <;> nlinarith
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hball hd
  have hε2 : ε ≤ m / 2 := hε0.trans (min_le_left _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s 0 + s 1 + 3 * s 2 + ε ≤ T3v s
    linarith
  all_goals first
    | exact hε2.trans c1.le | exact hε2.trans c2.le | exact hε2.trans c3.le
    | exact hε2.trans c4.le | exact hε2.trans c5.le

theorem measurableSet_oneD (h ρ' : ℝ) : MeasurableSet (oneD h ρ') :=
  (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
    (measurableSet_lt (measurable_pi_apply 0) measurable_const)
theorem measurableSet_twoD (h ρ' : ℝ) : MeasurableSet (twoD h ρ') :=
  (measurableSet_le measurable_const (measurable_pi_apply 1)).inter
    ((measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
      (measurableSet_lt (measurable_pi_apply 0) measurable_const))
theorem w_measurableSet_threeD (h ρ' : ℝ) : MeasurableSet (threeD h ρ') :=
  (measurableSet_le measurable_const (measurable_pi_apply 2)).inter
    ((measurableSet_lt (measurable_pi_apply 2) (measurable_pi_apply 1)).inter
      ((measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
        (measurableSet_lt (measurable_pi_apply 0) measurable_const)))
theorem w_measurableSet_fourD (h ρ' ε : ℝ) : MeasurableSet (fourD h ρ' ε) :=
  (w_measurable_init3 ((w_measurableSet_threeD h ρ').inter (measurableSet_expandSet ε))).inter
    ((measurableSet_le measurable_const (measurable_pi_apply 3)).inter
      (measurableSet_lt (measurable_pi_apply 3) (measurable_pi_apply 2)))

theorem w_frontier_expandSet_null (ε : ℝ) : volume (frontier (expandSet ε)) = 0 := by
  by_cases hε : 0 < ε
  · refine measure_mono_null (t := ⋃ i : Fin 3, ⋃ n : ℤ, {t : Fin 3 → ℝ | t i = n * ε}) ?_
      (measure_iUnion_null fun i => measure_iUnion_null fun n => w_volume_coord i _)
    intro t ht
    by_contra hG
    simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists] at hG
    refine w_not_mem_frontier ?_ ht
    have hfl : ∀ i, ∀ᶠ s in 𝓝 t, ⌊s i / ε⌋ = ⌊t i / ε⌋ := by
      intro i
      have hne : (⌊t i / ε⌋ : ℝ) ≠ t i / ε := by
        intro e; apply hG i ⌊t i / ε⌋; rw [e, div_mul_cancel₀ _ hε.ne']
      have hlt : (⌊t i / ε⌋ : ℝ) < t i / ε := lt_of_le_of_ne (Int.floor_le _) hne
      have hc : ContinuousAt (fun s : Fin 3 → ℝ => s i / ε) t := Continuous.continuousAt (by fun_prop)
      filter_upwards [hc.eventually (Ioo_mem_nhds hlt (Int.lt_floor_add_one _))] with s hs
      exact Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
    filter_upwards [Filter.eventually_all.mpr hfl] with s hs
    have hc : cellOf ε s = cellOf ε t := by simp only [cellOf, hs]
    show (0 < ε ∧ cellOf ε s ⊆ _) ↔ (0 < ε ∧ cellOf ε t ⊆ _)
    rw [hc]
  · have : expandSet ε = ∅ := by ext t; simp [expandSet, hε]
    rw [this, frontier_empty, measure_empty]

theorem w_frontier_threeD_null (h ρ' : ℝ) : volume (frontier (threeD h ρ')) = 0 :=
  w_fr_inter (w_fr_const_le 2 h) (w_fr_inter (w_fr_lt (by decide)) (w_fr_inter
    (w_fr_lt (by decide)) (w_fr_lt_const 0 ρ')))

theorem frontier_oneD_null (h ρ' : ℝ) : volume (frontier (oneD h ρ')) = 0 :=
  w_fr_inter (w_fr_const_le 0 h) (w_fr_lt_const 0 ρ')
theorem frontier_twoD_null (h ρ' : ℝ) : volume (frontier (twoD h ρ')) = 0 :=
  w_fr_inter (w_fr_const_le 1 h) (w_fr_inter (w_fr_lt (by decide)) (w_fr_lt_const 0 ρ'))
theorem frontier_threeA_null (h ρ' ε : ℝ) :
    volume (frontier (threeD h ρ' \ expandSet ε)) = 0 := by
  rw [Set.sdiff_eq]
  exact w_fr_inter (w_frontier_threeD_null h ρ')
    (by rw [frontier_compl]; exact w_frontier_expandSet_null ε)
theorem frontier_threeB_null (h ρ' ε : ℝ) :
    volume (frontier (threeD h ρ' ∩ expandSet ε)) = 0 :=
  w_fr_inter (w_frontier_threeD_null h ρ') (w_frontier_expandSet_null ε)
theorem frontier_fourD_null (h ρ' ε : ℝ) : volume (frontier (fourD h ρ' ε)) = 0 := by
  show volume (frontier (init3 ⁻¹' (threeD h ρ' ∩ expandSet ε) ∩
    ({t : Fin 4 → ℝ | h ≤ t 3} ∩ {t | t 3 < t 2}))) = 0
  refine w_fr_inter ?_ (w_fr_inter (w_fr_const_le 3 h) (w_fr_lt (by decide)))
  exact measure_mono_null (w_continuous_init3.frontier_preimage_subset _)
    (w_volume_init3_preimage (w_fr_inter (w_frontier_threeD_null h ρ') (w_frontier_expandSet_null ε)))

/-- Walls of the four-mark term: the walls of `T₃` in the first three
coordinates and the boundaries of the selected cells. -/
def W4 (bs : List FourthBox) : Set (Fin 4 → ℝ) :=
  {t | init3 t ∈ W3} ∪ ⋃ b ∈ bs, frontier (b.cell)

theorem isClosed_W4 (bs : List FourthBox) : IsClosed (W4 bs) :=
  (isClosed_W3.preimage w_continuous_init3).union
    (Set.Finite.isClosed_biUnion (s := {b | b ∈ bs}) bs.finite_toSet fun _ _ => isClosed_frontier)
theorem volume_W4 (bs : List FourthBox) : volume (W4 bs) = 0 :=
  measure_union_null (w_volume_init3_preimage volume_W3)
    ((measure_biUnion_null_iff (I := {b | b ∈ bs}) bs.finite_toSet.countable).mpr
      fun b _ => w_frontier_cell_null b.lo b.hi)

end Goldbach1745928.V7.Upper
