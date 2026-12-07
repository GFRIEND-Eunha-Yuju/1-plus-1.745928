import Goldbach1745928.V7.Weight.BuchstabRoot

/-!
# `S₁`, `S₂` lower bounds from the root Buchstab tree (member eunha2)

`s1_lower_proved`, `s2_lower_proved` reduce to
* four marked-transfer applications (root at `h` with BV cap `T₀ = 49/100`; first, second,
  third children with caps `level1`, `level2`, `level3`), whose `MarkedData` are
  `rootData0` (proved) and `rootData1_exists`, `rootData2_exists`, `rootData3_exists`;
* the density certificate `cert_root_tree` (content of `root.py`, mesh 4000).
-/

namespace Goldbach1745928.V7.Weight

open Finset MeasureTheory
open scoped Classical

/-- Buchstab floor `h = 1/500` of `root.py`. -/
noncomputable def hRoot : ℝ := 1 / 500

/-- Expansion margin for the second lower children (below the `1/D` resolution of
`root.py`, so every box counted by the script lies in `pos2 δRoot`). -/
noncomputable def δRoot : ℝ := 1 / 10 ^ 13

/-- Root application: no marks, cutoff `h`, BV cap `T₀ = 49/100`. -/
noncomputable def rootData0 (h : ℝ) (hh : 0 < h) : MarkedData 0 where
  D := rootDomain
  z := constCut h
  T := constCut (49 / 100)
  h := h
  h_pos := hh
  measurableSet_D := MeasurableSet.univ
  bounded_D := (Set.toFinite _).isBounded
  frontier_null := by simp [rootDomain]
  measurable_z := measurable_const
  continuousOn_z := continuousOn_const
  walls := ⟨∅, isClosed_empty, measure_empty, continuousOn_const⟩
  measurable_T := measurable_const
  bounded_T := ⟨49 / 100, fun _ _ => by norm_num [constCut]⟩
  decreasing := fun _ _ i => i.elim0
  marks_ge := fun _ _ i => i.elim0
  marks_le := fun _ _ i => i.elim0
  cutoff_ge := fun _ _ => le_rfl
  cutoff_le := fun _ _ i => i.elim0
  legal := fun _ _ => Or.inl (by norm_num [constCut])

theorem rootD1_eq (h z0 : ℝ) : rootD1 h z0 = singleDomain h z0 := by
  ext t
  simp [rootD1, extendDomain, singleDomain, constCut, rootDomain, Fin.last]

theorem capV1_ge_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 5) : 1 / 2 ≤ capV1 x := by
  unfold capV1
  refine le_min (le_min ?_ ?_) ?_ <;> linarith

theorem capV1_le (x : ℝ) : capV1 x ≤ 153 / 256 := by
  unfold capV1
  have h1 := min_le_left (min ((1 + x) / 2) ((32 - 34 * x) / 39)) (57 / 64 - 3 * x / 2)
  have h2 := min_le_right (min ((1 + x) / 2) ((32 - 34 * x) / 39)) (57 / 64 - 3 * x / 2)
  have h3 := min_le_left ((1 + x) / 2) ((32 - 34 * x) / 39)
  linarith

theorem level1_legal (t : Fin 1 → ℝ) (hh : hRoot ≤ t 0) (h1 : t 0 < 31 / 200) :
    CapLegal t hRoot (level1 (t 0)) := by
  have h0 : 0 ≤ t 0 := le_trans (by norm_num [hRoot]) hh
  have hv := capV1_ge_half h0 (by linarith)
  have hsq : MarkSquares t (level1 (t 0)) := by
    intro j
    rw [Subsingleton.elim j 0]
    have he : (univ.filter fun i : Fin 1 => i < 0) = ∅ := by ext i; simp
    rw [he, sum_empty, zero_add]
    exact lt_of_lt_of_le (by linarith) (hv.trans (le_max_left _ _))
  right
  refine ⟨max_lt (capV1_lt _) (capW_lt h0), hsq, ?_⟩
  rcases le_total (capW (t 0) (t 0) (t 0)) (capV1 (t 0)) with hc | hc
  · left
    refine ⟨univ, univ_nonempty, ?_, fun j hj => absurd (mem_univ j) hj⟩
    rw [Fin.sum_univ_one, level1, max_eq_left hc]
  · right
    refine ⟨Nat.one_pos, by norm_num [mu]; linarith, ?_⟩
    rw [level1, max_eq_right hc]
    simp only [slotBound]
    exact capW_anti (by simpa using hh) (by simpa using hh) (by linarith)

theorem level1_walls (a b : ℝ) : ∃ W : Set (Fin 1 → ℝ), IsClosed W ∧ volume W = 0 ∧
    ContinuousOn (fun t : Fin 1 → ℝ => level1 (t 0)) (closure (singleDomain a b) \ W) := by
  have hc : Continuous fun t : Fin 1 → ℝ => t 0 := continuous_apply 0
  refine ⟨{t | t 0 = 1 / 7} ∪ {t | t 0 = 25 / 224} ∪ {t | t 0 = 1 / 5}, ?_, ?_, ?_⟩
  · exact ((isClosed_eq hc continuous_const).union (isClosed_eq hc continuous_const)).union
      (isClosed_eq hc continuous_const)
  · exact measure_union_null (measure_union_null (volume_coord1_eq_zero _)
      (volume_coord1_eq_zero _)) (volume_coord1_eq_zero _)
  · intro x hx
    obtain ⟨-, hW⟩ := hx
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hW
    obtain ⟨⟨h1, h2⟩, h3⟩ := hW
    apply ContinuousAt.continuousWithinAt
    unfold level1
    refine ((continuous_capV1.comp hc).continuousAt).max (continuousAt_capW hc hc hc ?_)
    refine (ne_min_of_ne (ne_min_of_ne ?_ ?_) ?_).symm.symm
    all_goals
      intro h
      first
        | exact h1 (by linarith) | exact h2 (by linarith) | exact h3 (by linarith)

theorem measurable_level1 : Measurable fun t : Fin 1 → ℝ => level1 (t 0) := by
  have c0 : Measurable fun t : Fin 1 → ℝ => t 0 := measurable_pi_apply 0
  exact (continuous_capV1.measurable.comp c0).max (measurable_capW c0 c0 c0)

/-- First children `t₀ ∈ [h, z₀)`, cutoff `h`, cap `level1`, upper margin. -/
theorem rootData1_exists (z0 : ℝ) (hz0 : z0 ≤ 31 / 200) :
    ∃ M : MarkedData 1, M.D = rootD1 hRoot z0 ∧ M.z = constCut hRoot ∧
      M.T = (fun t => level1 (t 0)) ∧ UpperDraftHyp M := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hlo : ∀ t ∈ singleDomain hRoot z0, 1 / 2 ≤ level1 (t 0) := fun t ht =>
    (capV1_ge_half (hh.le.trans ht.1) (by linarith [ht.2])).trans (le_max_left _ _)
  refine ⟨{
    D := singleDomain hRoot z0
    z := constCut hRoot
    T := fun t => level1 (t 0)
    h := hRoot
    h_pos := hh
    measurableSet_D := measurableSet_singleDomain _ _
    bounded_D := singleDomain_bounded _ _
    frontier_null := frontier_singleDomain_null _ _
    measurable_z := measurable_const
    continuousOn_z := continuousOn_const
    walls := level1_walls _ _
    measurable_T := measurable_level1
    bounded_T := ⟨1, fun t ht => by
      have := hlo t ht
      have h2 : level1 (t 0) < 3 / 5 :=
        max_lt (capV1_lt (t 0)) (capW_lt (x := t 0) (y := t 0) (hh.le.trans ht.1))
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    decreasing := fun t _ i j hij => by
      exfalso
      have hi := i.isLt
      have hj := j.isLt
      have : i.val < j.val := hij
      omega
    marks_ge := fun t ht i => by rw [Subsingleton.elim i 0]; exact ht.1
    marks_le := fun t ht i => by rw [Subsingleton.elim i 0]; linarith [ht.2]
    cutoff_ge := fun _ _ => le_rfl
    cutoff_le := fun t ht i => by rw [Subsingleton.elim i 0]; exact ht.1
    legal := fun t ht => level1_legal t ht.1 (ht.2.trans_le hz0) },
    (rootD1_eq _ _).symm, rfl, rfl, upperDraftHyp_of_bv ⟨1 / 10, by norm_num, fun t ht => ?_⟩⟩
  have := hlo t ht
  have h2 : t 0 < z0 := ht.2
  change (1 + 1 / 10) * hRoot ≤ level1 (t 0) - ∑ i, t i ∧
    (1 + 1 / 10) * hRoot + ∑ i, t i + 1 / 10 ≤ 1 / 2
  rw [Fin.sum_univ_one]
  norm_num [hRoot]
  constructor <;> linarith

theorem mem_rootD2 {h z0 : ℝ} {t : Fin 2 → ℝ} :
    t ∈ rootD2 h z0 ↔ h ≤ t 0 ∧ t 0 < z0 ∧ h ≤ t 1 ∧ t 1 < t 0 := by
  simp only [rootD2, rootD1, extendDomain, rootDomain, lastCut, constCut, Set.mem_ofPred_eq,
    Set.mem_univ, true_and, and_assoc]
  rfl

/-- The affine function `t₀ + 3t₁ + δ` of `pos2`. -/
noncomputable def pos2f (δ : ℝ) : Aff 2 :=
  ((Aff.coord 0).add ((Aff.coord 1).lin 3 0)).add (Aff.const δ)

theorem rootD2_pos2_eq (h z0 δ : ℝ) : rootD2 h z0 ∩ pos2 δ =
    {x | (Aff.const h : Aff 2).eval x ≤ (Aff.coord 0).eval x} ∩
    {x | (Aff.coord 0 : Aff 2).eval x < (Aff.const z0).eval x} ∩
    {x | (Aff.const h : Aff 2).eval x ≤ (Aff.coord 1).eval x} ∩
    {x | (Aff.coord 1 : Aff 2).eval x < (Aff.coord 0).eval x} ∩
    {x | (pos2f δ).eval x < level2 ((Aff.coord 0).eval x) ((Aff.coord 1).eval x)} := by
  ext t
  simp only [Set.mem_inter_iff, mem_rootD2, pos2, pos2f, Set.mem_ofPred_eq, Aff.eval_add,
    Aff.eval_lin, Aff.eval_coord, Aff.eval_const]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, e⟩; exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, by linarith⟩
  · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩; exact ⟨⟨a, b, c, d⟩, by linarith⟩

theorem level2_legal (t : Fin 2 → ℝ) (hh : hRoot ≤ t 1) (h10 : t 1 < t 0)
    (h0 : t 0 < 31 / 200) : CapLegal t hRoot (level2 (t 0) (t 1)) := by
  have hp : 0 ≤ t 1 := le_trans (by norm_num [hRoot]) hh
  have hsq : ∀ T, 1 / 2 < T → MarkSquares t T := fun T hT =>
    markSquares_two (by linarith) (by linarith)
  have hmu : t ⟨0, two_pos⟩ < mu := by show t 0 < mu; norm_num [mu]; linarith
  unfold level2 level1
  refine capLegal_max (capLegal_max (capLegal_max ?_ ?_) ?_) (capLegal_max ?_ ?_)
  · exact capLegal_of (capV1_lt _) hsq fun hA => Or.inl (subsetRule_zero le_rfl (by linarith))
  · refine capLegal_of (capW_lt (by linarith)) hsq fun _ => Or.inr ⟨two_pos, hmu, ?_⟩
    simp only [slotBound]
    exact capW_anti (by simpa using h10.le) (by simp; linarith) (by linarith)
  · exact capLegal_of (capV1_lt _) hsq fun hA => Or.inl (subsetRule_one le_rfl (by linarith))
  · exact capLegal_of (capV1_lt _) hsq fun _ => Or.inl (subsetRule_univ le_rfl)
  · refine capLegal_of (capW_lt hp) hsq fun _ => Or.inr ⟨two_pos, hmu, ?_⟩
    simp only [slotBound]
    exact capW_anti (by simp) (by simpa using hh) (by linarith)

theorem level2_bounds (x y : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 5) (hy : 0 ≤ y) :
    1 / 2 ≤ level2 x y ∧ level2 x y < 3 / 5 := by
  constructor
  · exact (capV1_ge_half hx0 hx).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))
  · unfold level2 level1
    exact max_lt (max_lt (max_lt (capV1_lt _) (capW_lt hx0)) (capV1_lt _))
      (max_lt (capV1_lt _) (capW_lt hy))

/-- Expanded second children, cutoff `h`, cap `level2`. -/
theorem rootData2_exists (z0 : ℝ) (hz0 : z0 ≤ 31 / 200) :
    ∃ M : MarkedData 2, M.D = rootD2 hRoot z0 ∩ pos2 δRoot ∧ M.z = constCut hRoot ∧
      M.T = (fun t => level2 (t 0) (t 1)) := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  let L2 : PW fun t : Fin 2 → ℝ => level2 (t 0) (t 1) :=
    (level2' (Aff.coord 0) (Aff.coord 1)).congr fun x => by simp
  have hgood : ∀ p ∈ L2.W, Aff.Good p := by
    simp only [L2]
    pw_good
  have mem : ∀ t ∈ rootD2 hRoot z0 ∩ pos2 δRoot,
      hRoot ≤ t 0 ∧ t 0 < z0 ∧ hRoot ≤ t 1 ∧ t 1 < t 0 := fun t ht => mem_rootD2.mp ht.1
  refine ⟨{
    D := rootD2 hRoot z0 ∩ pos2 δRoot
    z := constCut hRoot
    T := fun t => level2 (t 0) (t 1)
    h := hRoot
    h_pos := hh
    measurableSet_D := ?_
    bounded_D := ?_
    frontier_null := ?_
    measurable_z := measurable_const
    continuousOn_z := continuousOn_const
    walls := ⟨wallSet L2.W, isClosed_wallSet _, volume_wallSet _ hgood,
      fun x hx => (L2.cont x hx.2).continuousWithinAt⟩
    measurable_T := L2.meas
    bounded_T := ⟨1, fun t ht => by
      obtain ⟨a, b, c, d⟩ := mem t ht
      have := level2_bounds (t 0) (t 1) (by linarith) (by linarith) (by linarith)
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    decreasing := fun t ht i j hij => by
      have h10 := (mem t ht).2.2.2
      fin_cases i <;> fin_cases j <;> simp_all
    marks_ge := fun t ht i => by
      obtain ⟨a, b, c, d⟩ := mem t ht
      fin_cases i
      · simp only [Fin.zero_eta]; exact a
      · simp only [Fin.mk_one]; exact c
    marks_le := fun t ht i => by
      obtain ⟨a, b, c, d⟩ := mem t ht
      fin_cases i
      · simp only [Fin.zero_eta]; linarith
      · simp only [Fin.mk_one]; linarith
    cutoff_ge := fun _ _ => le_rfl
    cutoff_le := fun t ht i => by
      obtain ⟨a, b, c, d⟩ := mem t ht
      fin_cases i
      · simp only [Fin.zero_eta]; exact a
      · simp only [Fin.mk_one]; exact c
    legal := fun t ht => by
      obtain ⟨a, b, c, d⟩ := mem t ht
      exact level2_legal t c d (by linarith) }, rfl, rfl, rfl⟩
  · rw [rootD2_pos2_eq]
    exact ((((measurableSet_le (PW.ofAff _).meas (PW.ofAff _).meas).inter
      (measurableSet_lt (PW.ofAff _).meas (PW.ofAff _).meas)).inter
      (measurableSet_le (PW.ofAff _).meas (PW.ofAff _).meas)).inter
      (measurableSet_lt (PW.ofAff _).meas (PW.ofAff _).meas)).inter
      (measurableSet_lt (PW.ofAff _).meas (level2' _ _).meas)
  · refine (Metric.isBounded_Icc (0 : Fin 2 → ℝ) 1).subset fun t ht => ?_
    obtain ⟨a, b, c, d⟩ := mem t ht
    constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
  · rw [rootD2_pos2_eq]
    refine measure_mono_null (frontier_inter_subset' _ _) (measure_union_null ?_
      (PW.volume_frontier_lt (PW.ofAff _) (level2' _ _) (by unfold pos2f; pw_good)))
    refine measure_mono_null (frontier_inter_subset' _ _) (measure_union_null ?_
      (PW.volume_frontier_lt (PW.ofAff _) (PW.ofAff _) (by pw_good)))
    refine measure_mono_null (frontier_inter_subset' _ _) (measure_union_null ?_
      (PW.volume_frontier_le (PW.ofAff _) (PW.ofAff _) (by pw_good)))
    exact measure_mono_null (frontier_inter_subset' _ _) (measure_union_null
      (PW.volume_frontier_le (PW.ofAff _) (PW.ofAff _) (by pw_good))
      (PW.volume_frontier_lt (PW.ofAff _) (PW.ofAff _) (by pw_good)))

theorem markSquares_three {t : Fin 3 → ℝ} {T : ℝ} (h0 : 2 * t 0 < T) (h1 : t 0 + 2 * t 1 < T)
    (h2 : t 0 + t 1 + 2 * t 2 < T) : MarkSquares t T := by
  intro j
  fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_three] <;> linarith

theorem subsetRule3 {t : Fin 3 → ℝ} {T : ℝ} (I : Finset (Fin 3)) (hI : I.Nonempty)
    (hT : T ≤ capV1 (∑ i ∈ I, t i))
    (hc : ∀ j ∉ I, (∑ i ∈ I, t i) + (∑ i, if i < j ∧ i ∉ I then t i else 0) + 2 * t j < T) :
    SubsetRule t T :=
  ⟨I, hI, hT, fun j hj => by rw [Finset.sum_filter]; exact hc j hj⟩

theorem mem_rootD3 {h z0 δ : ℝ} {t : Fin 3 → ℝ} :
    t ∈ rootD3 h z0 δ ↔ (h ≤ t 0 ∧ t 0 < z0 ∧ h ≤ t 1 ∧ t 1 < t 0) ∧
      t 0 + 3 * t 1 + δ < level2 (t 0) (t 1) ∧ h ≤ t 2 ∧ t 2 < t 1 := by
  simp only [rootD3, extendDomain, Set.mem_inter_iff, mem_rootD2, pos2, lastCut,
    Set.mem_ofPred_eq, Fin.init]
  have e0 : (Fin.castSucc 0 : Fin 3) = 0 := rfl
  have e1 : (Fin.castSucc 1 : Fin 3) = 1 := rfl
  have e2 : (Fin.last 2 : Fin 3) = 2 := rfl
  rw [e0, e1, e2]
  exact and_assoc

theorem level3_ge_level2 (x y z : ℝ) : level2 x y ≤ level3 x y z :=
  (le_max_left _ _).trans (le_max_left _ _)

section subset3
variable {t : Fin 3 → ℝ} {T : ℝ}

theorem subset3_0 (hT : T ≤ capV1 (t 0)) (h1 : t 0 + 2 * t 1 < T)
    (h2 : t 0 + t 1 + 2 * t 2 < T) : SubsetRule t T := by
  refine subsetRule3 {0} (by decide) (by simpa using hT) fun j hj => ?_
  fin_cases j <;> simp [Fin.sum_univ_three] at hj ⊢ <;> linarith

theorem subset3_1 (hT : T ≤ capV1 (t 1)) (h1 : t 1 + 2 * t 0 < T)
    (h2 : t 1 + t 0 + 2 * t 2 < T) : SubsetRule t T := by
  refine subsetRule3 {1} (by decide) (by simpa using hT) fun j hj => ?_
  fin_cases j <;> simp [Fin.sum_univ_three] at hj ⊢ <;> linarith

theorem subset3_01 (hT : T ≤ capV1 (t 0 + t 1)) (h2 : t 0 + t 1 + 2 * t 2 < T) :
    SubsetRule t T := by
  refine subsetRule3 {0, 1} (by decide) (by simpa using hT) fun j hj => ?_
  fin_cases j <;> simp [Fin.sum_univ_three] at hj ⊢ ; linarith

theorem subset3_univ (hT : T ≤ capV1 (t 0 + t 1 + t 2)) : SubsetRule t T :=
  subsetRule3 univ (by decide) (by simpa [Fin.sum_univ_three] using hT) fun j hj =>
    absurd (mem_univ j) hj

theorem subset3_02 (hT : T ≤ capV1 (t 0 + t 2)) (h1 : t 0 + 2 * t 1 + t 2 < T) :
    SubsetRule t T := by
  refine subsetRule3 {0, 2} (by decide) (by simpa using hT) fun j hj => ?_
  fin_cases j <;> simp [Fin.sum_univ_three] at hj ⊢ ; linarith

theorem subset3_12 (hT : T ≤ capV1 (t 1 + t 2)) (h1 : 2 * t 0 + t 1 + t 2 < T) :
    SubsetRule t T := by
  refine subsetRule3 {1, 2} (by decide) (by simpa using hT) fun j hj => ?_
  fin_cases j <;> simp at hj ⊢ ; linarith

end subset3

/-- Legality of a max under a side condition `P` on the value. -/
theorem capLegal_max_of {r : ℕ} {t : Fin r → ℝ} {z A B : ℝ} {P : ℝ → Prop}
    (hA : P A → CapLegal t z A) (hB : P B → CapLegal t z B) :
    P (max A B) → CapLegal t z (max A B) := by
  rcases max_choice A B with h | h <;> rw [h] <;> assumption

theorem level3_legal (t : Fin 3 → ℝ) (hh : hRoot ≤ t 2) (h21 : t 2 < t 1) (h10 : t 1 < t 0)
    (h0 : t 0 < 31 / 200) (hpos : t 0 + t 1 + 2 * t 2 < level3 (t 0) (t 1) (t 2)) :
    CapLegal t (t 2) (level3 (t 0) (t 1) (t 2)) := by
  have hp : 0 ≤ t 2 := le_trans (by norm_num [hRoot]) hh
  have hmu : t ⟨0, by norm_num⟩ < mu := by show t 0 < mu; norm_num [mu]; linarith
  have s1 : slotBound t (t 2) 1 = t 1 := by simp [slotBound]
  have s2 : slotBound t (t 2) 2 = t 2 := by simp [slotBound]
  -- `P A`: the third square at value `A`
  have tv : ∀ A, A ≤ capW (t 0) (t 1) (t 2) → t 0 + t 1 + 2 * t 2 < A →
      CapLegal t (t 2) A := by
    intro A hA hP
    by_cases hA2 : A ≤ 1 / 2
    · exact Or.inl hA2
    · have hA2' := not_le.mp hA2
      refine Or.inr ⟨hA.trans_lt (capW_lt (by linarith)),
        markSquares_three (by linarith) (by linarith) hP, Or.inr ⟨by norm_num, hmu, ?_⟩⟩
      rw [s1, s2]
      exact hA
  have sv : ∀ A, A < 3 / 5 → (1 / 2 < A → t 0 + t 1 + 2 * t 2 < A → SubsetRule t A) →
      t 0 + t 1 + 2 * t 2 < A → CapLegal t (t 2) A := by
    intro A hA3 hr hP
    by_cases hA2 : A ≤ 1 / 2
    · exact Or.inl hA2
    · have hA2' := not_le.mp hA2
      exact Or.inr ⟨hA3, markSquares_three (by linarith) (by linarith) hP, Or.inl (hr hA2' hP)⟩
  have pl : ∀ A B : ℝ, (B < A → A < 3 / 5) → ((B < A → 1 / 2 < A →
      t 0 + t 1 + 2 * t 2 < A → SubsetRule t A)) →
      t 0 + t 1 + 2 * t 2 < psiLt A B → CapLegal t (t 2) (psiLt A B) := by
    intro A B h3 hr hP
    unfold psiLt at hP ⊢
    split_ifs with hB
    · rw [if_pos hB] at hP
      exact sv A (h3 hB) (hr hB) hP
    · exact Or.inl (by norm_num)
  revert hpos
  unfold level3 level2 level1
  refine capLegal_max_of (capLegal_max_of (capLegal_max_of (capLegal_max_of (capLegal_max_of
    ?_ ?_) ?_) (capLegal_max_of ?_ ?_)) ?_) (capLegal_max_of (capLegal_max_of ?_ ?_)
    (capLegal_max_of ?_ ?_))
  · exact sv _ (capV1_lt _) fun _ hP => subset3_0 le_rfl (by linarith) hP
  · exact tv _ (capW_anti h10.le (by linarith) (by linarith))
  · exact sv _ (capV1_lt _) fun _ hP => subset3_1 le_rfl (by linarith) (by linarith)
  · exact sv _ (capV1_lt _) fun _ hP => subset3_01 le_rfl hP
  · exact tv _ (capW_anti le_rfl h21.le (by linarith))
  · exact sv _ (capV1_lt _) fun _ _ => subset3_univ le_rfl
  · exact tv _ le_rfl
  · exact tv _ (capW_swap_le (by linarith) h21.le (by linarith))
  · exact pl _ _ (fun _ => capV1_lt _) fun hB _ _ => subset3_02 le_rfl hB
  · exact pl _ _ (fun _ => capV1_lt _) fun hB _ _ => subset3_12 le_rfl hB

theorem level3_lt (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hx : 0 ≤ x) :
    level3 x y z < 3 / 5 := by
  have hp : ∀ A B, A < 3 / 5 → psiLt A B < 3 / 5 := fun A B h => by
    unfold psiLt; split_ifs <;> linarith
  unfold level3 level2 level1
  exact max_lt (max_lt (max_lt (max_lt (max_lt (capV1_lt _) (capW_lt hx)) (capV1_lt _))
    (max_lt (capV1_lt _) (capW_lt hy))) (capV1_lt _))
    (max_lt (max_lt (capW_lt hz) (capW_lt hy)) (max_lt (hp _ _ (capV1_lt _)) (hp _ _ (capV1_lt _))))

noncomputable def pos2f3 (δ : ℝ) : Aff 3 :=
  ((Aff.coord 0).add ((Aff.coord 1).lin 3 0)).add (Aff.const δ)

theorem rootD3_eq (h z0 δ : ℝ) : rootD3 h z0 δ =
    {x | (Aff.const h : Aff 3).eval x ≤ (Aff.coord 0).eval x} ∩
    {x | (Aff.coord 0 : Aff 3).eval x < (Aff.const z0).eval x} ∩
    {x | (Aff.const h : Aff 3).eval x ≤ (Aff.coord 1).eval x} ∩
    {x | (Aff.coord 1 : Aff 3).eval x < (Aff.coord 0).eval x} ∩
    {x | (pos2f3 δ).eval x < level2 ((Aff.coord 0).eval x) ((Aff.coord 1).eval x)} ∩
    {x | (Aff.const h : Aff 3).eval x ≤ (Aff.coord 2).eval x} ∩
    {x | (Aff.coord 2 : Aff 3).eval x < (Aff.coord 1).eval x} := by
  ext t
  simp only [Set.mem_inter_iff, mem_rootD3, pos2f3, Set.mem_ofPred_eq, Aff.eval_add,
    Aff.eval_lin, Aff.eval_coord, Aff.eval_const]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, e, f, g⟩; exact ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, by linarith⟩, f⟩, g⟩
  · rintro ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩; exact ⟨⟨a, b, c, d⟩, by linarith, f, g⟩

theorem frontier_rootD3_null (z0 : ℝ) : volume (frontier (rootD3 hRoot z0 δRoot)) = 0 := by
  rw [rootD3_eq]
  have g2 : ∀ p ∈ PW.cmpWalls (PW.ofAff (pos2f3 δRoot)) (level2' (Aff.coord 0 : Aff 3)
      (Aff.coord 1)), Aff.Good p := by unfold pos2f3; pw_good
  have c01 : ∃ i, (Aff.coord 1 : Aff 3).c i ≠ (Aff.coord 0 : Aff 3).c i :=
    ⟨0, by simp [Aff.coord]⟩
  have c21 : ∃ i, (Aff.coord 2 : Aff 3).c i ≠ (Aff.coord 1 : Aff 3).c i :=
    ⟨1, by simp [Aff.coord]⟩
  have k : ∀ j : Fin 3, ∃ i, (Aff.const hRoot : Aff 3).c i ≠ (Aff.coord j : Aff 3).c i :=
    fun j => ⟨j, by simp [Aff.coord, Aff.const]⟩
  have k' : ∃ i, (Aff.coord 0 : Aff 3).c i ≠ (Aff.const z0 : Aff 3).c i :=
    ⟨0, by simp [Aff.coord, Aff.const]⟩
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (volume_frontier_aff_lt _ _ c21))
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (volume_frontier_aff_le _ _ (k 2)))
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (PW.volume_frontier_lt (PW.ofAff _) (level2' _ _) g2))
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (volume_frontier_aff_lt _ _ c01))
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (volume_frontier_aff_le _ _ (k 1)))
  exact measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null (volume_frontier_aff_le _ _ (k 0)) (volume_frontier_aff_lt _ _ k'))

noncomputable def level3PW : PW fun t : Fin 3 → ℝ => level3 (t 0) (t 1) (t 2) :=
  (level3' (Aff.coord 0) (Aff.coord 1) (Aff.coord 2)).congr fun x => by simp

theorem level3W_good : ∀ p ∈ level3PW.W, Aff.Good p := by
  unfold level3PW
  pw_good

theorem measurableSet_rootD3 (z0 : ℝ) : MeasurableSet (rootD3 hRoot z0 δRoot) := by
  rw [rootD3_eq]
  have mo := fun a : Aff 3 => (PW.ofAff a).meas
  exact (((((((measurableSet_le (mo _) (mo _)).inter (measurableSet_lt (mo _) (mo _))).inter
    (measurableSet_le (mo _) (mo _))).inter (measurableSet_lt (mo _) (mo _))).inter
    (measurableSet_lt (mo _) (level2' _ _).meas)).inter (measurableSet_le (mo _) (mo _))).inter
    (measurableSet_lt (mo _) (mo _)))

theorem bounded_rootD3 (z0 : ℝ) (hz0 : z0 ≤ 31 / 200) :
    Bornology.IsBounded (rootD3 hRoot z0 δRoot) := by
  refine (Metric.isBounded_Icc (0 : Fin 3 → ℝ) 1).subset fun t ht => ?_
  obtain ⟨⟨a, b, c, d⟩, e, f, g⟩ := mem_rootD3.mp ht
  have h0 : (0 : ℝ) ≤ hRoot := by norm_num [hRoot]
  constructor <;> intro i <;> fin_cases i
  all_goals first
    | (show (0 : ℝ) ≤ t 0; linarith) | (show (0 : ℝ) ≤ t 1; linarith)
    | (show (0 : ℝ) ≤ t 2; linarith) | (show t 0 ≤ 1; linarith)
    | (show t 1 ≤ 1; linarith) | (show t 2 ≤ 1; linarith)

theorem decreasing_rootD3 {z0 : ℝ} (t : Fin 3 → ℝ) (ht : t ∈ rootD3 hRoot z0 δRoot) :
    StrictAnti t := by
  obtain ⟨⟨-, -, -, d⟩, -, -, g⟩ := mem_rootD3.mp ht
  refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
  fin_cases i
  · exact d
  · exact g

theorem marks_rootD3 (z0 : ℝ) (hz0 : z0 ≤ 31 / 200) (t : Fin 3 → ℝ)
    (ht : t ∈ rootD3 hRoot z0 δRoot) : (∀ i, hRoot ≤ t i) ∧ ∀ i, t i ≤ 1 := by
  obtain ⟨⟨a, b, c, d⟩, e, f, g⟩ := mem_rootD3.mp ht
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
  all_goals first
    | (show hRoot ≤ t 0; linarith) | (show hRoot ≤ t 1; linarith) | (show hRoot ≤ t 2; linarith)
    | (show t 0 ≤ 1; linarith) | (show t 1 ≤ 1; linarith) | (show t 2 ≤ 1; linarith)

/-- Third children, cutoff at the third mark, cap `level3`, upper margin (from `pos2`). -/
theorem rootData3_exists (z0 : ℝ) (hz0 : z0 ≤ 31 / 200) :
    ∃ M : MarkedData 3, M.D = rootD3 hRoot z0 δRoot ∧ M.z = lastCut ∧
      M.T = (fun t => level3 (t 0) (t 1) (t 2)) ∧
      ∃ c > 0, ∀ t ∈ M.D, (1 + c) * M.z t ≤ M.T t - ∑ i, t i := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hδ : (0 : ℝ) < δRoot := by norm_num [δRoot]
  have mem := fun t (ht : t ∈ rootD3 hRoot z0 δRoot) => mem_rootD3.mp ht
  have lb : ∀ t ∈ rootD3 hRoot z0 δRoot, t 0 + 3 * t 1 + δRoot < level3 (t 0) (t 1) (t 2) :=
    fun t ht => (mem t ht).2.1.trans_le (level3_ge_level2 _ _ _)
  refine ⟨{
    D := rootD3 hRoot z0 δRoot
    z := lastCut
    T := fun t => level3 (t 0) (t 1) (t 2)
    h := hRoot
    h_pos := hh
    measurableSet_D := ?_
    bounded_D := ?_
    frontier_null := ?_
    measurable_z := (continuous_apply _).measurable
    continuousOn_z := (continuous_apply _).continuousOn
    walls := ⟨wallSet level3PW.W, isClosed_wallSet _, volume_wallSet _ level3W_good,
      fun x hx => (level3PW.cont x hx.2).continuousWithinAt⟩
    measurable_T := level3PW.meas
    bounded_T := ⟨1, fun t ht => by
      obtain ⟨⟨a, b, c, d⟩, e, f, g⟩ := mem t ht
      have h1 := (level2_bounds (t 0) (t 1) (by linarith) (by linarith) (by linarith)).1
      have h2 := level3_ge_level2 (t 0) (t 1) (t 2)
      have h3 := level3_lt (t 0) (t 1) (t 2) (by linarith) (by linarith) (by linarith)
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    decreasing := fun t ht => decreasing_rootD3 t ht
    marks_ge := fun t ht => (marks_rootD3 z0 hz0 t ht).1
    marks_le := fun t ht => (marks_rootD3 z0 hz0 t ht).2
    cutoff_ge := fun t ht => (mem t ht).2.2.1
    cutoff_le := fun t ht i => by
      obtain ⟨⟨a, b, c, d⟩, e, f, g⟩ := mem t ht
      show t 2 ≤ t i
      fin_cases i
      · show t 2 ≤ t 0; linarith
      · show t 2 ≤ t 1; linarith
      · exact le_rfl
    legal := fun t ht => by
      obtain ⟨⟨a, b, c, d⟩, e, f, g⟩ := mem t ht
      have := lb t ht
      exact level3_legal t f g d (by linarith) (by linarith) }, rfl, rfl, rfl, δRoot, hδ,
    fun t ht => ?_⟩
  · exact measurableSet_rootD3 z0
  · exact bounded_rootD3 z0 hz0
  · exact frontier_rootD3_null z0
  · obtain ⟨⟨a, b, c, d⟩, e, f, g⟩ := mem t ht
    have := lb t ht
    have hm : δRoot * t 2 ≤ δRoot := mul_le_of_le_one_right hδ.le (by linarith)
    change (1 + δRoot) * t 2 ≤ level3 (t 0) (t 1) (t 2) - ∑ i, t i
    rw [Fin.sum_univ_three]
    have e2 : (1 + δRoot) * t 2 = t 2 + δRoot * t 2 := by ring
    rw [e2]
    linarith

/-- Density lower bound of the root tree. -/
noncomputable def rootTreeDensity (z0 : ℝ) : ℝ :=
  lowerDensity rootDomain (constCut hRoot) (constCut (49 / 100))
    - upperDensity (rootD1 hRoot z0) (constCut hRoot) (fun t => level1 (t 0))
    + lowerDensity (rootD2 hRoot z0 ∩ pos2 δRoot) (constCut hRoot) (fun t => level2 (t 0) (t 1))
    - upperDensity (rootD3 hRoot z0 δRoot) lastCut (fun t => level3 (t 0) (t 1) (t 2))

section subset3u
variable {t : Fin 3 → ℝ} {T A : ℝ}

/-- Subset part of `UniformLegal`: cap test at `A`, complement tests at `T`. -/
def SubsetU (t : Fin 3 → ℝ) (T A : ℝ) : Prop :=
  ∃ I : Finset (Fin 3), I.Nonempty ∧ A ≤ capV1 (∑ i ∈ I, t i) ∧
    ∀ j ∉ I, (∑ i ∈ I, t i) + (∑ i ∈ univ.filter (fun i => i < j ∧ i ∉ I), t i) +
      2 * t j < T

theorem subsetU3_0 (hT : A ≤ capV1 (t 0)) (h1 : t 0 + 2 * t 1 < T)
    (h2 : t 0 + t 1 + 2 * t 2 < T) : SubsetU t T A := by
  refine ⟨{0}, by decide, by simpa using hT, fun j hj => ?_⟩
  rw [Finset.sum_filter]
  fin_cases j <;> simp [Fin.sum_univ_three] at hj ⊢ <;> linarith

theorem subsetU3_1 (hT : A ≤ capV1 (t 1)) (h1 : t 1 + 2 * t 0 < T)
    (h2 : t 1 + t 0 + 2 * t 2 < T) : SubsetU t T A := by
  refine ⟨{1}, by decide, by simpa using hT, fun j hj => ?_⟩
  rw [Finset.sum_filter]
  fin_cases j <;> simp [Fin.sum_univ_three] at hj ⊢ <;> linarith

theorem subsetU3_01 (hT : A ≤ capV1 (t 0 + t 1)) (h2 : t 0 + t 1 + 2 * t 2 < T) :
    SubsetU t T A := by
  refine ⟨{0, 1}, by decide, by simpa using hT, fun j hj => ?_⟩
  rw [Finset.sum_filter]
  fin_cases j <;> simp [Fin.sum_univ_three] at hj ⊢ ; linarith

end subset3u

/-- Continuous fallback level for the third root children: `max(2t₀, t₀+3t₁) + δ/2`. -/
noncomputable def rootFb3 (t : Fin 3 → ℝ) : ℝ := max (2 * t 0) (t 0 + 3 * t 1) + δRoot / 2

theorem rootFb3_uniformLegal (z0 : ℝ) (hz0 : z0 ≤ 31 / 200) (t : Fin 3 → ℝ)
    (ht : t ∈ rootD3 hRoot z0 δRoot) : UniformLegal (δRoot / 2) t (t 2) (rootFb3 t) := by
  obtain ⟨⟨a, b, c, d⟩, e, f, g⟩ := mem_rootD3.mp ht
  have hδ : δRoot = 1 / 10 ^ 13 := rfl
  have hh : hRoot = 1 / 500 := rfl
  unfold rootFb3
  by_cases hB : max (2 * t 0) (t 0 + 3 * t 1) + δRoot / 2 ≤ 1 / 2 - δRoot / 2
  · exact Or.inl hB
  have hm : max (2 * t 0) (t 0 + 3 * t 1) = t 0 + 3 * t 1 := by
    refine max_eq_right ?_
    by_contra hc
    rw [max_eq_left (not_le.mp hc).le] at hB
    exact hB (by rw [hδ]; linarith)
  rw [hm] at hB ⊢
  have hB' := not_le.mp hB
  have hL : t 0 + 3 * t 1 + δRoot / 2 + δRoot / 2 < level2 (t 0) (t 1) := by linarith
  have hl3 := (level2_bounds (t 0) (t 1) (by linarith) (by linarith) (by linarith)).2
  refine Or.inr ⟨by linarith, markSquares_three (by linarith) (by linarith) (by linarith), ?_⟩
  set T := t 0 + 3 * t 1 + δRoot / 2 with hTd
  have tv : ∀ B, B ≤ capW (t 0) (t 1) (t 2) → T + δRoot / 2 < B →
      ∃ h0 : 0 < 3, δRoot / 2 ≤ t ⟨0, h0⟩ ∧ t ⟨0, h0⟩ + δRoot / 2 ≤ mu ∧
        T + δRoot / 2 ≤ capW (t ⟨0, h0⟩) (slotBound t (t 2) 1) (slotBound t (t 2) 2) := by
    intro B hB1 hB2
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · show δRoot / 2 ≤ t 0
      rw [hδ]; rw [hh] at a; linarith
    · show t 0 + δRoot / 2 ≤ mu
      rw [hδ, mu]; linarith
    · have s1 : slotBound t (t 2) 1 = t 1 := by simp [slotBound]
      have s2 : slotBound t (t 2) 2 = t 2 := by simp [slotBound]
      rw [s1, s2]
      exact (hB2.le.trans hB1)
  have hp : (0 : ℝ) ≤ t 2 := by rw [hh] at f; linarith
  have hd0 : (0 : ℝ) < δRoot := by rw [hδ]; norm_num
  have hd1 : δRoot < 1 / 100 := by rw [hδ]; norm_num
  have h0b : t 0 < 31 / 200 := by linarith
  revert hL
  unfold level2 level1
  intro hL
  rcases max_choice (max (max (capV1 (t 0)) (capW (t 0) (t 0) (t 0))) (capV1 (t 1)))
    (max (capV1 (t 0 + t 1)) (capW (t 0) (t 1) (t 1))) with h | h <;> rw [h] at hL
  · rcases max_choice (max (capV1 (t 0)) (capW (t 0) (t 0) (t 0))) (capV1 (t 1)) with h' | h' <;>
      rw [h'] at hL
    · rcases max_choice (capV1 (t 0)) (capW (t 0) (t 0) (t 0)) with h'' | h'' <;> rw [h''] at hL
      · exact Or.inl (subsetU3_0 hL.le (by linarith) (by linarith))
      · exact Or.inr (tv _ (capW_anti d.le (by linarith) (by linarith)) hL)
    · exact Or.inl (subsetU3_1 hL.le (by linarith) (by linarith))
  · rcases max_choice (capV1 (t 0 + t 1)) (capW (t 0) (t 1) (t 1)) with h' | h' <;> rw [h'] at hL
    · exact Or.inl (subsetU3_01 hL.le (by linarith))
    · exact Or.inr (tv _ (capW_anti le_rfl g.le (by linarith)) hL)

/-- Upper hypothesis for the third children (needs a continuous uniformly legal fallback
level; BV `1/2 - c` fails where `t₀+t₁+2t₂ > 1/2`). OPEN. -/
theorem rootData3_upperHyp (z0 : ℝ) (hz0 : z0 ≤ 31 / 200) (M : MarkedData 3)
    (hD : M.D = rootD3 hRoot z0 δRoot) (hz : M.z = lastCut)
    (hT : M.T = fun t => level3 (t 0) (t 1) (t 2)) : UpperDraftHyp M := by
  have hδ : (0 : ℝ) < δRoot := by norm_num [δRoot]
  refine ⟨δRoot / 2, by linarith, rootFb3, by unfold rootFb3; fun_prop, fun t ht => ?_⟩
  rw [hD] at ht
  obtain ⟨⟨a, b, c, d⟩, e, f, g⟩ := mem_rootD3.mp ht
  have lb : t 0 + 3 * t 1 + δRoot < level3 (t 0) (t 1) (t 2) :=
    e.trans_le (level3_ge_level2 _ _ _)
  have h2 : t 2 ≤ 1 := by linarith [show (31 : ℝ) / 200 ≤ 1 by norm_num]
  have hm : δRoot / 2 * t 2 ≤ δRoot / 2 := mul_le_of_le_one_right (by linarith) h2
  rw [hz, hT]
  refine ⟨?_, ?_, rootFb3_uniformLegal z0 hz0 t ht⟩
  · change (1 + δRoot / 2) * t 2 ≤ level3 (t 0) (t 1) (t 2) - ∑ i, t i
    rw [Fin.sum_univ_three]; nlinarith
  · change (1 + δRoot / 2) * t 2 ≤ rootFb3 t - ∑ i, t i
    rw [Fin.sum_univ_three]; unfold rootFb3
    have := le_max_right (2 * t 0) (t 0 + 3 * t 1)
    nlinarith

/-- Root tree via the marked transfer. -/
theorem rootTree_transfer (hT : MarkedTransferDraft) (z0 : ℝ) (hz : hRoot ≤ z0)
    (hz0 : z0 ≤ 31 / 200) :
    AsymptoticLower (markedNormalized 0 rootDomain (constCut z0)) (rootTreeDensity z0) := by
  obtain ⟨M1, hD1, hz1, hT1, hm1⟩ := rootData1_exists z0 hz0
  obtain ⟨M2, hD2, hz2, hT2⟩ := rootData2_exists z0 hz0
  obtain ⟨M3, hD3, hz3, hT3, -⟩ := rootData3_exists z0 hz0
  have hm3 := rootData3_upperHyp z0 hz0 M3 hD3 hz3 hT3
  have k0 := (hT 0 (rootData0 hRoot (by norm_num [hRoot]))).1
  have k1 := (hT 1 M1).2 hm1
  have k2 := (hT 2 M2).1
  have k3 := (hT 3 M3).2 hm3
  rw [hD1, hz1, hT1] at k1
  rw [hD2, hz2, hT2] at k2
  rw [hD3, hz3, hT3] at k3
  exact rootTree_lower hz k0 k1 k2 k3

theorem asymptoticLower_mono_const {f : ℕ → ℝ} {a b : ℝ} (hf : AsymptoticLower f a)
    (hba : b ≤ a) : AsymptoticLower f b := by
  intro ε hε
  obtain ⟨n, hn⟩ := hf ε hε
  exact ⟨n, fun N hN he => by linarith [hn N hN he]⟩

/-- `S₁` from its numerical certificate (proved in `BuchstabRootFinal`). -/
theorem s1_lower_of_cert (hc : transcriptEndpoints.s1 ≤ rootTreeDensity (9 / 100))
    (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 0) transcriptEndpoints.s1 := by
  have e : sieveNormalizedMark 0 = markedNormalized 0 rootDomain (constCut (9 / 100)) :=
    funext sieveNormalizedMark_s1
  rw [e]
  exact asymptoticLower_mono_const
    (rootTree_transfer hT (9 / 100) (by norm_num [hRoot]) (by norm_num)) hc

/-- `S₂` from its numerical certificate (proved in `BuchstabRootFinal`). -/
theorem s2_lower_of_cert (hc : transcriptEndpoints.s2 ≤ rootTreeDensity (31 / 200))
    (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 1) transcriptEndpoints.s2 := by
  have e : sieveNormalizedMark 1 = markedNormalized 0 rootDomain (constCut (31 / 200)) :=
    funext sieveNormalizedMark_s2
  rw [e]
  exact asymptoticLower_mono_const
    (rootTree_transfer hT (31 / 200) (by norm_num [hRoot]) le_rfl) hc

end Goldbach1745928.V7.Weight
