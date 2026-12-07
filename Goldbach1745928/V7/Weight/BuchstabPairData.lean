import Goldbach1745928.V7.Weight.BuchstabS3Final

/-!
# Marked data of the pair tree (`S₈`, `S₉`; eunha2)

Definitions of the pair tree (positive region `pairPos`, third children `pairD3`, improved
cap `pairCap3`) and the three `MarkedData` used by `pairTree_transfer` (`pairTreeData_exists`).
-/

namespace Goldbach1745928.V7.Weight

open Finset MeasureTheory
open scoped Classical

/-- Positive region of the pair lower term (margin `δ`). -/
def pairPos (δ : ℝ) : Set (Fin 2 → ℝ) := {t | t 0 + t 1 + 2 * α3 + δ < pairCap t}

/-- Third children of the expanded pair term. -/
def pairD3 (a b c d δ : ℝ) : Set (Fin 3 → ℝ) :=
  extendDomain (pairDomain a b c d ∩ pairPos δ) (constCut α3) hRoot

/-- Improved third upper cap (contains Lichtman's `V(t₀,t₁,t₂)`, with strict `ψ`). -/
noncomputable def pairCap3 (t : Fin 3 → ℝ) : ℝ :=
  max (pairCap (Fin.init t)) (level3 (t 0) (t 1) (t 2))

/-- Margin of the pair expansion (below the `1/D` resolution of `pair_gain.py`). -/
noncomputable def δPair : ℝ := 1 / 10 ^ 13

/-! ## `pairCap` as a piecewise-affine function -/

noncomputable def pairCapF (x y : ℝ) : ℝ := pairCap ![x, y]

theorem pairCap_eq_F (t : Fin 2 → ℝ) : pairCap t = pairCapF (t 0) (t 1) := by
  unfold pairCapF
  congr 1
  ext i
  fin_cases i <;> rfl

noncomputable def pairCapRaw' {n : ℕ} (a b : Aff n) :
    PW fun x => if a.eval x ≤ 25 / 128 then
      max (max (max (capV1 (a.eval x)) (capV1 (b.eval x)))
        (max (capV1 (a.eval x + b.eval x)) (capW (a.eval x) (b.eval x) (9 / 100))))
        (max (capW (a.eval x) (9 / 100) (b.eval x)) (1 / 2))
      else max (capV1 (a.eval x)) (1 / 2) :=
  PW.ite_le (PW.ofAff a) (PW.ofAff (Aff.const (25 / 128)))
    ((((PW.capV1' a).max (PW.capV1' b)).max
      ((PW.capV1' (a.add b)).max (PW.capW' a b (Aff.const (9 / 100))))).max
      ((PW.capW' a (Aff.const (9 / 100)) b).max (PW.ofAff (Aff.const (1 / 2)))))
    ((PW.capV1' a).max (PW.ofAff (Aff.const (1 / 2))))
    |>.congr fun x => by simp

noncomputable def pairCapF' {n : ℕ} (a b : Aff n) :
    PW fun x => pairCapF (a.eval x) (b.eval x) :=
  (PW.ite_lt (PW.ofAff ((a.add b).add (Aff.const (2 * (9 / 100))))) (pairCapRaw' a b)
    (pairCapRaw' a b) (PW.ofAff (Aff.const (1 / 2)))).congr fun x => by
      simp [pairCapF, pairCap, pairCapRaw]

/-- Positivity comparison function. -/
noncomputable def pairPosF {n : ℕ} (i j : Fin n) (δ : ℝ) : Aff n :=
  ((Aff.coord i).add (Aff.coord j)).add (Aff.const (2 * (9 / 100) + δ))

theorem pairPos_eq (δ : ℝ) : pairPos δ =
    {x | (pairPosF 0 1 δ : Aff 2).eval x <
      pairCapF ((Aff.coord 0 : Aff 2).eval x) ((Aff.coord 1 : Aff 2).eval x)} := by
  ext t
  simp only [pairPos, pairPosF, Set.mem_ofPred_eq, Aff.eval_add, Aff.eval_coord, Aff.eval_const,
    ← pairCap_eq_F, α3]
  constructor <;> intro h <;> linarith

theorem frontier_pairPos_null (δ : ℝ) : volume (frontier (pairPos δ)) = 0 := by
  rw [pairPos_eq]
  refine PW.volume_frontier_lt (PW.ofAff _) (pairCapF' _ _) ?_
  unfold pairCapF' pairCapRaw' pairPosF
  pw_good

theorem measurableSet_pairPos (δ : ℝ) : MeasurableSet (pairPos δ) := by
  rw [pairPos_eq]
  exact measurableSet_lt (PW.ofAff _).meas (pairCapF' _ _).meas

theorem mem_pairD3 {a b c d δ : ℝ} {t : Fin 3 → ℝ} :
    t ∈ pairD3 a b c d δ ↔ (a ≤ t 0 ∧ t 0 < b ∧ c ≤ t 1 ∧ t 1 < d ∧ t 1 < t 0) ∧
      t 0 + t 1 + 2 * α3 + δ < pairCapF (t 0) (t 1) ∧ hRoot ≤ t 2 ∧ t 2 < α3 := by
  simp only [pairD3, extendDomain, Set.mem_inter_iff, pairDomain, pairPos, constCut,
    Set.mem_ofPred_eq, pairCap_eq_F]
  have e0 : Fin.init t 0 = t 0 := rfl
  have e1 : Fin.init t 1 = t 1 := rfl
  have e2 : t (Fin.last 2) = t 2 := rfl
  rw [e0, e1, e2]
  exact and_assoc

theorem pairD3_eq (a b c d δ : ℝ) : pairD3 a b c d δ =
    {x | (Aff.const a : Aff 3).eval x ≤ (Aff.coord 0).eval x} ∩
    {x | (Aff.coord 0 : Aff 3).eval x < (Aff.const b).eval x} ∩
    {x | (Aff.const c : Aff 3).eval x ≤ (Aff.coord 1).eval x} ∩
    {x | (Aff.coord 1 : Aff 3).eval x < (Aff.const d).eval x} ∩
    {x | (Aff.coord 1 : Aff 3).eval x < (Aff.coord 0).eval x} ∩
    {x | (pairPosF 0 1 δ : Aff 3).eval x <
      pairCapF ((Aff.coord 0 : Aff 3).eval x) ((Aff.coord 1 : Aff 3).eval x)} ∩
    {x | (Aff.const hRoot : Aff 3).eval x ≤ (Aff.coord 2).eval x} ∩
    {x | (Aff.coord 2 : Aff 3).eval x < (Aff.const α3).eval x} := by
  ext t
  simp only [Set.mem_inter_iff, mem_pairD3, pairPosF, Set.mem_ofPred_eq, Aff.eval_add,
    Aff.eval_coord, Aff.eval_const]
  have e : (2 : ℝ) * α3 = 2 * (9 / 100) := by norm_num [α3]
  rw [e]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, by linarith⟩, h7⟩, h8⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨⟨h1, h2, h3, h4, h5⟩, by linarith, h7, h8⟩

theorem frontier_pairD3_null (a b c d δ : ℝ) : volume (frontier (pairD3 a b c d δ)) = 0 := by
  rw [pairD3_eq]
  have g2 : ∀ p ∈ PW.cmpWalls (PW.ofAff (pairPosF 0 1 δ : Aff 3))
      (pairCapF' (Aff.coord 0 : Aff 3) (Aff.coord 1)), Aff.Good p := by
    unfold pairCapF' pairCapRaw' pairPosF; pw_good
  have c01 : ∃ i, (Aff.coord 1 : Aff 3).c i ≠ (Aff.coord 0 : Aff 3).c i :=
    ⟨0, by simp [Aff.coord]⟩
  have k : ∀ (e : ℝ) (j : Fin 3), ∃ i, (Aff.const e : Aff 3).c i ≠ (Aff.coord j : Aff 3).c i :=
    fun e j => ⟨j, by simp [Aff.coord, Aff.const]⟩
  have k' : ∀ (e : ℝ) (j : Fin 3), ∃ i, (Aff.coord j : Aff 3).c i ≠ (Aff.const e : Aff 3).c i :=
    fun e j => ⟨j, by simp [Aff.coord, Aff.const]⟩
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (volume_frontier_aff_lt _ _ (k' _ _)))
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (volume_frontier_aff_le _ _ (k _ 2)))
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (PW.volume_frontier_lt (PW.ofAff _) (pairCapF' _ _) g2))
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (volume_frontier_aff_lt _ _ c01))
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (volume_frontier_aff_lt _ _ (k' _ _)))
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (volume_frontier_aff_le _ _ (k _ 1)))
  exact measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null (volume_frontier_aff_le _ _ (k _ 0)) (volume_frontier_aff_lt _ _ (k' _ _)))

theorem measurableSet_pairD3 (a b c d δ : ℝ) : MeasurableSet (pairD3 a b c d δ) := by
  rw [pairD3_eq]
  have mo := fun e : Aff 3 => (PW.ofAff e).meas
  exact ((((((((measurableSet_le (mo _) (mo _)).inter (measurableSet_lt (mo _) (mo _))).inter
    (measurableSet_le (mo _) (mo _))).inter (measurableSet_lt (mo _) (mo _))).inter
    (measurableSet_lt (mo _) (mo _))).inter (measurableSet_lt (mo _) (pairCapF' _ _).meas)).inter
    (measurableSet_le (mo _) (mo _))).inter (measurableSet_lt (mo _) (mo _)))

theorem frontier_pairPos_inter_null (a b c d δ : ℝ) :
    volume (frontier (pairDomain a b c d ∩ pairPos δ)) = 0 :=
  measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null (pairDomain_regular a b c d).2.2 (frontier_pairPos_null δ))

theorem frontier_pairPos_diff_null (a b c d δ : ℝ) :
    volume (frontier (pairDomain a b c d \ pairPos δ)) = 0 := by
  rw [Set.sdiff_eq]
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null (pairDomain_regular a b c d).2.2 ?_)
  rw [frontier_compl]
  exact frontier_pairPos_null δ

/-! ## Legality of `pairCap3` -/

theorem capV1_eq_of_le {x : ℝ} (_h0 : 0 ≤ x) (h1 : x ≤ 25 / 128) : capV1 x = (1 + x) / 2 := by
  unfold capV1
  exact le_antisymm (min_le_of_left_le (min_le_left _ _))
    (le_min (le_min le_rfl (by linarith)) (by linarith))

theorem capV1_mono_small {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 25 / 128) :
    capV1 x ≤ capV1 y := by
  rw [capV1_eq_of_le h0 (hxy.trans h1), capV1_eq_of_le (h0.trans hxy) h1]
  linarith

theorem capW_pos_bound {x y z : ℝ} (h : 0 < capW x y z) : (1 + x) / 2 ≤ 153 / 256 - 3 * z / 8 := by
  unfold capW psi at h
  split_ifs at h with hB
  · exact hB.trans ((min_le_left _ _).trans (min_le_right _ _))
  · exact absurd h (lt_irrefl 0)

/-- The three squares at level `A`. -/
def Q3 (t : Fin 3 → ℝ) (A : ℝ) : Prop :=
  2 * t 0 < A ∧ t 0 + 2 * t 1 < A ∧ t 0 + t 1 + 2 * t 2 < A

theorem capLegal_max_Q {t : Fin 3 → ℝ} {z A B : ℝ}
    (hA : Q3 t A → CapLegal t z A) (hB : Q3 t B → CapLegal t z B) :
    Q3 t (max A B) → CapLegal t z (max A B) :=
  capLegal_max_of hA hB

theorem capLegal_ite_Q {t : Fin 3 → ℝ} {z A B : ℝ} {p : Prop} [Decidable p]
    (hA : p → Q3 t A → CapLegal t z A) (hB : ¬p → Q3 t B → CapLegal t z B) :
    Q3 t (if p then A else B) → CapLegal t z (if p then A else B) := by
  by_cases hp : p
  · rw [if_pos hp]; exact hA hp
  · rw [if_neg hp]; exact hB hp

section leaves
variable {t : Fin 3 → ℝ} {A : ℝ} (hp : 0 ≤ t 2) (h21 : t 2 < t 1) (h10 : t 1 < t 0)
  (h1 : t 1 ≤ 1 / 5) (hmu : t 0 < 25 / 128)
include hp h21 h10 h1 hmu

set_option linter.unusedSectionVars false in
theorem leaf_sub {A : ℝ} (hA : A < 3 / 5) (hr : Q3 t A → SubsetRule t A) :
    Q3 t A → CapLegal t (t 2) A := fun hQ => by
  by_cases h : A ≤ 1 / 2
  · exact Or.inl h
  · exact Or.inr ⟨hA, markSquares_three hQ.1 hQ.2.1 hQ.2.2, Or.inl (hr hQ)⟩

theorem leaf_v0 (hA : A ≤ capV1 (t 0)) : Q3 t A → CapLegal t (t 2) A :=
  leaf_sub hp h21 h10 h1 hmu (hA.trans_lt (capV1_lt _)) fun hQ => subset3_0 hA hQ.2.1 hQ.2.2

theorem leaf_v01 (hA : A ≤ capV1 (t 0 + t 1)) : Q3 t A → CapLegal t (t 2) A :=
  leaf_sub hp h21 h10 h1 hmu (hA.trans_lt (capV1_lt _)) fun hQ => subset3_01 hA hQ.2.2

theorem leaf_vu (hA : A ≤ capV1 (t 0 + t 1 + t 2)) : Q3 t A → CapLegal t (t 2) A :=
  leaf_sub hp h21 h10 h1 hmu (hA.trans_lt (capV1_lt _)) fun _ => subset3_univ hA

set_option linter.unusedSectionVars false in
theorem leaf_w (hA : A ≤ capW (t 0) (t 1) (t 2)) : Q3 t A → CapLegal t (t 2) A := fun hQ => by
  by_cases h : A ≤ 1 / 2
  · exact Or.inl h
  · refine Or.inr ⟨hA.trans_lt (capW_lt hp), markSquares_three hQ.1 hQ.2.1 hQ.2.2,
      Or.inr ⟨by norm_num, by show t 0 < mu; unfold mu; exact hmu, ?_⟩⟩
    have s1 : slotBound t (t 2) 1 = t 1 := by simp [slotBound]
    have s2 : slotBound t (t 2) 2 = t 2 := by simp [slotBound]
    rw [s1, s2]
    exact hA

theorem leaf_psi (X B : ℝ) (hX : X < 3 / 5) (hr : B < X → Q3 t X → SubsetRule t X) :
    Q3 t (psiLt X B) → CapLegal t (t 2) (psiLt X B) := by
  unfold psiLt
  split_ifs with hB
  · exact leaf_sub hp h21 h10 h1 hmu hX (hr hB)
  · exact fun _ => Or.inl (by norm_num)

theorem leaf_level3 : Q3 t (level3 (t 0) (t 1) (t 2)) →
    CapLegal t (t 2) (level3 (t 0) (t 1) (t 2)) := by
  have h0 : 0 ≤ t 1 := by linarith
  have v10 := capV1_mono_small h0 h10.le hmu.le
  unfold level3 level2 level1
  refine capLegal_max_Q (capLegal_max_Q (capLegal_max_Q (capLegal_max_Q (capLegal_max_Q
    ?_ ?_) ?_) (capLegal_max_Q ?_ ?_)) ?_) (capLegal_max_Q (capLegal_max_Q ?_ ?_)
    (capLegal_max_Q ?_ ?_))
  · exact leaf_v0 hp h21 h10 h1 hmu le_rfl
  · exact leaf_w hp h21 h10 h1 hmu (capW_anti h10.le (by linarith) (by linarith))
  · exact leaf_v0 hp h21 h10 h1 hmu v10
  · exact leaf_v01 hp h21 h10 h1 hmu le_rfl
  · exact leaf_w hp h21 h10 h1 hmu (capW_anti le_rfl h21.le (by linarith))
  · exact leaf_vu hp h21 h10 h1 hmu le_rfl
  · exact leaf_w hp h21 h10 h1 hmu le_rfl
  · exact leaf_w hp h21 h10 h1 hmu (capW_swap_le (by linarith) h21.le h1)
  · exact leaf_psi hp h21 h10 h1 hmu _ _ (capV1_lt _) fun hB _ => subset3_02 le_rfl hB
  · exact leaf_psi hp h21 h10 h1 hmu _ _ (capV1_lt _) fun hB _ => subset3_12 le_rfl hB

/-- The lifted pair cap (`pairCapF (t₀) (t₁)` with the third square from the cutoff). -/
theorem leaf_pairCap (h9 : 9 / 100 ≤ t 1) (h29 : t 2 ≤ 9 / 100) :
    Q3 t (pairCapF (t 0) (t 1)) → CapLegal t (t 2) (pairCapF (t 0) (t 1)) := by
  have h0 : 0 ≤ t 1 := by linarith
  have v10 := capV1_mono_small h0 h10.le hmu.le
  have bv : ∀ A : ℝ, A ≤ 1 / 2 → Q3 t A → CapLegal t (t 2) A := fun A h _ => Or.inl h
  have hw : capW (t 0) (t 1) (9 / 100) ≤ capW (t 0) (t 1) (t 2) :=
    capW_anti le_rfl h29 (by linarith)
  unfold pairCapF pairCap pairCapRaw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine capLegal_ite_Q (fun _ => capLegal_ite_Q (fun _ => ?_) (fun _ => ?_))
    (fun _ => bv _ le_rfl)
  · refine capLegal_max_Q (capLegal_max_Q (capLegal_max_Q ?_ ?_) (capLegal_max_Q ?_ ?_))
      (capLegal_max_Q ?_ (bv _ le_rfl))
    · exact leaf_v0 hp h21 h10 h1 hmu le_rfl
    · exact leaf_v0 hp h21 h10 h1 hmu v10
    · exact leaf_v01 hp h21 h10 h1 hmu le_rfl
    · exact leaf_w hp h21 h10 h1 hmu hw
    · exact leaf_w hp h21 h10 h1 hmu ((capW_swap_le (by linarith) h9 h1).trans hw)
  · exact capLegal_max_Q (leaf_v0 hp h21 h10 h1 hmu le_rfl) (bv _ le_rfl)

end leaves

theorem pairCap3_legal {a b c d δ : ℝ} (hc : α3 ≤ c) (hb : b ≤ 25 / 128) (hd : d ≤ 31 / 200)
    (hδ : 0 ≤ δ) (t : Fin 3 → ℝ) (ht : t ∈ pairD3 a b c d δ) :
    CapLegal t (lastCut t) (pairCap3 t) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩ := mem_pairD3.mp ht
  have hα : α3 = 9 / 100 := rfl
  have hh : hRoot = 1 / 500 := rfl
  rw [hα] at hc h6 h8
  rw [hh] at h7
  have e : pairCap3 t = max (pairCapF (t 0) (t 1)) (level3 (t 0) (t 1) (t 2)) := by
    unfold pairCap3; rw [pairCap_eq_F]; rfl
  change CapLegal t (t 2) (pairCap3 t)
  have hQ : Q3 t (pairCap3 t) := by
    have := le_max_left (pairCapF (t 0) (t 1)) (level3 (t 0) (t 1) (t 2))
    rw [← e] at this
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [e] at hQ ⊢
  have hp : 0 ≤ t 2 := by linarith
  exact capLegal_max_Q (leaf_pairCap hp (by linarith) h5 (by linarith) (by linarith)
    (by linarith) h8.le) (leaf_level3 hp (by linarith) h5 (by linarith) (by linarith)) hQ

/-! ## The three `MarkedData` -/

theorem walls_pairCap_sub {a b c d : ℝ} (hc : 0 ≤ c) {D : Set (Fin 2 → ℝ)}
    (hD : D ⊆ pairDomain a b c d) :
    ∃ W : Set (Fin 2 → ℝ), IsClosed W ∧ volume W = 0 ∧ ContinuousOn pairCap (closure D \ W) := by
  obtain ⟨W, h1, h2, h3⟩ := (pairCap_regular a b c d hc).2.2
  exact ⟨W, h1, h2, h3.mono (Set.sdiff_subset_sdiff_left (closure_mono hD))⟩

theorem pairData1_exists (a b c d : ℝ) (hc : α3 ≤ c) (hb : b ≤ 25 / 128) (hd : d ≤ 31 / 200) :
    ∃ M : MarkedData 2, M.D = pairDomain a b c d ∩ pairPos δPair ∧ M.z = constCut hRoot ∧
      M.T = pairCap := by
  have hα : α3 = 9 / 100 := rfl
  have hh : hRoot = 1 / 500 := rfl
  rw [hα] at hc
  let P := pairData a b c d hc (by linarith) (by linarith) (Or.inl hb)
  refine ⟨{ P with
    D := pairDomain a b c d ∩ pairPos δPair
    z := constCut hRoot
    h := hRoot
    h_pos := by rw [hh]; norm_num
    measurableSet_D := (pairDomain_regular a b c d).1.inter (measurableSet_pairPos _)
    bounded_D := (pairDomain_regular a b c d).2.1.subset Set.inter_subset_left
    frontier_null := frontier_pairPos_inter_null a b c d δPair
    measurable_z := measurable_const
    continuousOn_z := continuousOn_const
    walls := walls_pairCap_sub (by linarith) Set.inter_subset_left
    bounded_T := ⟨1, fun t ht => by
      have := pairCap_bounds t (by linarith [ht.1.2.2.1])
      change |pairCap t| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    decreasing := fun t ht => P.decreasing t ht.1
    marks_ge := fun t ht i => by
      have := P.marks_ge t ht.1 i
      change 9 / 100 ≤ t i at this
      rw [hh]; linarith
    marks_le := fun t ht => P.marks_le t ht.1
    cutoff_ge := fun _ _ => le_rfl
    cutoff_le := fun t ht i => by
      have := P.marks_ge t ht.1 i
      change 9 / 100 ≤ t i at this
      change hRoot ≤ t i
      rw [hh]; linarith
    legal := fun t ht => by
      have hl := P.legal t ht.1
      have hm := P.marks_ge t ht.1
      change CapLegal t (9 / 100) (pairCap t) at hl
      change ∀ i, 9 / 100 ≤ t i at hm
      exact capLegal_mono_z (by simp only [constCut]; rw [hh]; norm_num)
        (fun i => by linarith [hm i]) (by simp only [constCut]; rw [hh]; norm_num) hl }, rfl, rfl, rfl⟩

theorem pairData2_exists (a b c d : ℝ) (hc : α3 ≤ c) (hb : b ≤ 25 / 128) (hd : d ≤ 31 / 200) :
    ∃ M : MarkedData 2, M.D = pairDomain a b c d \ pairPos δPair ∧ M.z = constCut α3 ∧
      M.T = pairCap := by
  have hα : α3 = 9 / 100 := rfl
  rw [hα] at hc ⊢
  let P := pairData a b c d hc (by linarith) (by linarith) (Or.inl hb)
  refine ⟨{ P with
    D := pairDomain a b c d \ pairPos δPair
    measurableSet_D := (pairDomain_regular a b c d).1.diff (measurableSet_pairPos _)
    bounded_D := (pairDomain_regular a b c d).2.1.subset Set.sdiff_subset
    frontier_null := frontier_pairPos_diff_null a b c d δPair
    continuousOn_z := continuousOn_const
    walls := walls_pairCap_sub (by linarith) Set.sdiff_subset
    bounded_T := ⟨1, fun t ht => by
      have := pairCap_bounds t (by linarith [ht.1.2.2.1])
      change |pairCap t| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    decreasing := fun t ht => P.decreasing t ht.1
    marks_ge := fun t ht => P.marks_ge t ht.1
    marks_le := fun t ht => P.marks_le t ht.1
    cutoff_ge := fun t ht => P.cutoff_ge t ht.1
    cutoff_le := fun t ht => P.cutoff_le t ht.1
    legal := fun t ht => P.legal t ht.1 }, rfl, rfl, rfl⟩

theorem pairCap3_eq (t : Fin 3 → ℝ) :
    pairCap3 t = max (pairCapF (t 0) (t 1)) (level3 (t 0) (t 1) (t 2)) := by
  unfold pairCap3; rw [pairCap_eq_F]; rfl

noncomputable def pairCap3PW : PW pairCap3 :=
  ((pairCapF' (Aff.coord 0 : Aff 3) (Aff.coord 1)).max level3PW).congr fun x => by
    rw [pairCap3_eq]; simp

theorem pairCap3W_good : ∀ p ∈ pairCap3PW.W, Aff.Good p := by
  unfold pairCap3PW pairCapF' pairCapRaw' level3PW
  pw_good

theorem pairCapF_bounds (x y : ℝ) (hy : 0 ≤ y) : 1 / 2 ≤ pairCapF x y ∧ pairCapF x y < 3 / 5 :=
  pairCap_bounds _ hy

theorem pairD3_bounds {a b c d δ : ℝ} (hc : α3 ≤ c) (hb : b ≤ 25 / 128) {t : Fin 3 → ℝ}
    (ht : t ∈ pairD3 a b c d δ) :
    hRoot ≤ t 2 ∧ t 2 < 9 / 100 ∧ 9 / 100 ≤ t 1 ∧ t 1 < t 0 ∧ t 0 < 25 / 128 ∧
      t 0 + t 1 + 2 * (9 / 100) + δ < pairCapF (t 0) (t 1) ∧ t 1 < d := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩ := mem_pairD3.mp ht
  have hα : α3 = 9 / 100 := rfl
  rw [hα] at hc h6 h8
  exact ⟨h7, h8, by linarith, h5, by linarith, h6, h4⟩

theorem pairD3_uniformLegal {a b c d : ℝ} (hc : α3 ≤ c) (hb : b ≤ 25 / 128)
    (hd : d ≤ 31 / 200) (t : Fin 3 → ℝ) (ht : t ∈ pairD3 a b c d δPair) :
    UniformLegal (δPair / 2) t (t 2) (t 0 + t 1 + 2 * (9 / 100) + δPair / 2) := by
  obtain ⟨h7, h8, h3, h5, h0, h6, h4⟩ := pairD3_bounds hc hb ht
  have hδ : δPair = 1 / 10 ^ 13 := rfl
  have hh : hRoot = 1 / 500 := rfl
  have hd0 : (0 : ℝ) < δPair := by rw [hδ]; norm_num
  have hd1 : δPair < 1 / 100 := by rw [hδ]; norm_num
  rw [hh] at h7
  set T := t 0 + t 1 + 2 * (9 / 100) + δPair / 2 with hTd
  by_cases hB : T ≤ 1 / 2 - δPair / 2
  · exact Or.inl hB
  have hB' := not_le.mp hB
  have hL : T + δPair / 2 < pairCapF (t 0) (t 1) := by linarith
  have hl3 := (pairCapF_bounds (t 0) (t 1) (by linarith)).2
  refine Or.inr ⟨by linarith, markSquares_three (by linarith) (by linarith) (by linarith), ?_⟩
  have v10 := capV1_mono_small (by linarith) h5.le h0.le
  have tv : ∀ B, B ≤ capW (t 0) (t 1) (9 / 100) → T + δPair / 2 < B →
      ∃ h0 : 0 < 3, δPair / 2 ≤ t ⟨0, h0⟩ ∧ t ⟨0, h0⟩ + δPair / 2 ≤ mu ∧
        T + δPair / 2 ≤ capW (t ⟨0, h0⟩) (slotBound t (t 2) 1) (slotBound t (t 2) 2) := by
    intro B hB1 hB2
    have hpos : 0 < capW (t 0) (t 1) (9 / 100) := by linarith
    have hb := capW_pos_bound hpos
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · show δPair / 2 ≤ t 0
      linarith
    · show t 0 + δPair / 2 ≤ mu
      unfold mu; linarith
    · have s1 : slotBound t (t 2) 1 = t 1 := by simp [slotBound]
      have s2 : slotBound t (t 2) 2 = t 2 := by simp [slotBound]
      rw [s1, s2]
      exact (hB2.le.trans hB1).trans (capW_anti le_rfl h8.le (by linarith))
  revert hL
  unfold pairCapF pairCap pairCapRaw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  intro hL
  simp only [h0.le, ↓reduceIte] at hL
  split_ifs at hL with hpos
  swap
  · exfalso; linarith
  rcases max_choice (max (max (capV1 (t 0)) (capV1 (t 1)))
    (max (capV1 (t 0 + t 1)) (capW (t 0) (t 1) (9 / 100))))
    (max (capW (t 0) (9 / 100) (t 1)) (1 / 2)) with h | h <;> rw [h] at hL
  · rcases max_choice (max (capV1 (t 0)) (capV1 (t 1)))
      (max (capV1 (t 0 + t 1)) (capW (t 0) (t 1) (9 / 100))) with h' | h' <;> rw [h'] at hL
    · rcases max_choice (capV1 (t 0)) (capV1 (t 1)) with h'' | h'' <;> rw [h''] at hL
      · exact Or.inl (subsetU3_0 hL.le (by linarith) (by linarith))
      · exact Or.inl (subsetU3_0 (hL.le.trans v10) (by linarith) (by linarith))
    · rcases max_choice (capV1 (t 0 + t 1)) (capW (t 0) (t 1) (9 / 100)) with h'' | h'' <;>
        rw [h''] at hL
      · exact Or.inl (subsetU3_01 hL.le (by linarith))
      · exact Or.inr (tv _ le_rfl hL)
  · rcases max_choice (capW (t 0) (9 / 100) (t 1)) (1 / 2) with h' | h' <;> rw [h'] at hL
    · exact Or.inr (tv _ (capW_swap_le (by linarith) h3 (by linarith)) hL)
    · exfalso; linarith

theorem pairData3_exists (a b c d : ℝ) (hc : α3 ≤ c) (hb : b ≤ 25 / 128) (hd : d ≤ 31 / 200) :
    ∃ M : MarkedData 3, M.D = pairD3 a b c d δPair ∧ M.z = lastCut ∧ M.T = pairCap3 ∧
      UpperDraftHyp M := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hh' : hRoot = 1 / 500 := rfl
  have hδ : (0 : ℝ) < δPair := by norm_num [δPair]
  have hd1 : δPair < 1 / 100 := by norm_num [δPair]
  have bd := fun t (ht : t ∈ pairD3 a b c d δPair) => pairD3_bounds hc hb ht
  refine ⟨{
    D := pairD3 a b c d δPair
    z := lastCut
    T := pairCap3
    h := hRoot
    h_pos := hh
    measurableSet_D := measurableSet_pairD3 a b c d δPair
    bounded_D := (Metric.isBounded_Icc (0 : Fin 3 → ℝ) 1).subset fun t ht => by
      obtain ⟨h7, h8, h3, h5, h0, h6, -⟩ := bd t ht
      rw [hh'] at h7
      constructor <;> intro i <;> fin_cases i
      all_goals first
        | (show (0 : ℝ) ≤ t 0; linarith) | (show (0 : ℝ) ≤ t 1; linarith)
        | (show (0 : ℝ) ≤ t 2; linarith) | (show t 0 ≤ 1; linarith)
        | (show t 1 ≤ 1; linarith) | (show t 2 ≤ 1; linarith)
    frontier_null := frontier_pairD3_null a b c d δPair
    measurable_z := (continuous_apply _).measurable
    continuousOn_z := (continuous_apply _).continuousOn
    walls := ⟨wallSet pairCap3PW.W, isClosed_wallSet _, volume_wallSet _ pairCap3W_good,
      fun x hx => (pairCap3PW.cont x hx.2).continuousWithinAt⟩
    measurable_T := pairCap3PW.meas
    bounded_T := ⟨1, fun t ht => by
      obtain ⟨h7, h8, h3, h5, h0, h6, -⟩ := bd t ht
      rw [hh'] at h7
      have b1 := pairCapF_bounds (t 0) (t 1) (by linarith)
      have b2 := level3_lt (t 0) (t 1) (t 2) (by linarith) (by linarith) (by linarith)
      rw [pairCap3_eq]
      have b3 := le_max_left (pairCapF (t 0) (t 1)) (level3 (t 0) (t 1) (t 2))
      have b4 := max_lt b1.2 b2
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    decreasing := fun t ht => by
      obtain ⟨h7, h8, h3, h5, h0, h6, -⟩ := bd t ht
      refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
      fin_cases i
      · exact h5
      · show t 2 < t 1; linarith
    marks_ge := fun t ht i => by
      obtain ⟨h7, h8, h3, h5, h0, h6, -⟩ := bd t ht
      rw [hh'] at h7 ⊢
      fin_cases i
      · show 1 / 500 ≤ t 0; linarith
      · show 1 / 500 ≤ t 1; linarith
      · exact h7
    marks_le := fun t ht i => by
      obtain ⟨h7, h8, h3, h5, h0, h6, -⟩ := bd t ht
      fin_cases i
      · show t 0 ≤ 1; linarith
      · show t 1 ≤ 1; linarith
      · show t 2 ≤ 1; linarith
    cutoff_ge := fun t ht => (bd t ht).1
    cutoff_le := fun t ht i => by
      obtain ⟨h7, h8, h3, h5, h0, h6, -⟩ := bd t ht
      show t 2 ≤ t i
      fin_cases i
      · show t 2 ≤ t 0; linarith
      · show t 2 ≤ t 1; linarith
      · exact le_rfl
    legal := pairCap3_legal hc hb hd hδ.le }, rfl, rfl, rfl, ?_⟩
  refine ⟨δPair / 2, by linarith, fun t => t 0 + t 1 + 2 * (9 / 100) + δPair / 2,
    by fun_prop, fun t ht => ⟨?_, ?_, pairD3_uniformLegal hc hb hd t ht⟩⟩
  · obtain ⟨h7, h8, h3, h5, h0, h6, -⟩ := bd t ht
    have hm : δPair / 2 * t 2 ≤ δPair / 2 := mul_le_of_le_one_right (by linarith) (by linarith)
    change (1 + δPair / 2) * t 2 ≤ pairCap3 t - ∑ i, t i
    rw [Fin.sum_univ_three, pairCap3_eq]
    have := le_max_left (pairCapF (t 0) (t 1)) (level3 (t 0) (t 1) (t 2))
    nlinarith
  · obtain ⟨h7, h8, h3, h5, h0, h6, -⟩ := bd t ht
    have hm : δPair / 2 * t 2 ≤ δPair / 2 := mul_le_of_le_one_right (by linarith) (by linarith)
    change (1 + δPair / 2) * t 2 ≤ (t 0 + t 1 + 2 * (9 / 100) + δPair / 2) - ∑ i, t i
    rw [Fin.sum_univ_three]
    nlinarith

end Goldbach1745928.V7.Weight
