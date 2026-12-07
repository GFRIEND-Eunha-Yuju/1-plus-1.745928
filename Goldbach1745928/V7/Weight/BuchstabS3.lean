import Goldbach1745928.V7.Weight.BuchstabS12

/-!
# `S₃` upper bound with the single-mark Buchstab saving (V7 §5, `single_gain.py`; eunha2)

`S₃ = S(𝒜_{p}, N^α) = S(𝒜_p, N^h) − Σ_{q ∈ [N^h, N^α)} S(𝒜_{pq}, q)` (exact Buchstab step);
upper for the first term at cap `singleCap`, lower for the second with the improved cap
`s3Cap2 = max(singleCap t₀, v(t₁), v(t₀+t₁), w(t₀,t₁,t₁))`.
-/

namespace Goldbach1745928.V7.Weight

open Finset MeasureTheory
open scoped Classical

/-- Combination of an upper and a lower bound for a difference. -/
theorem asymptoticUpper_sub {f g k : ℕ → ℝ} {a b : ℝ} (hfg : ∀ N, 2 ≤ N → f N = g N - k N)
    (hg : AsymptoticUpper g a) (hk : AsymptoticLower k b) : AsymptoticUpper f (a - b) := by
  intro ε hε
  obtain ⟨n1, k1⟩ := hg (ε / 2) (by positivity)
  obtain ⟨n2, k2⟩ := hk (ε / 2) (by positivity)
  refine ⟨max (max n1 n2) 2, fun N hN he => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  rw [hfg N hN.2]
  linarith [k1 N hN.1.1 he, k2 N hN.1.2 he]

noncomputable def α3 : ℝ := 9 / 100
noncomputable def d03 : ℝ := 25 / 128

/-- Second-level children of `S₃`: `t₀ ∈ [α, d₀)`, `t₁ ∈ [h, α)`. -/
def s3D2 : Set (Fin 2 → ℝ) := extendDomain (singleDomain α3 d03) (constCut α3) hRoot

/-- Improved second lower cap. -/
noncomputable def s3Cap2 (t : Fin 2 → ℝ) : ℝ :=
  max (max (singleCap (t 0)) (capV1 (t 1))) (max (capV1 (t 0 + t 1)) (capW (t 0) (t 1) (t 1)))

theorem mem_s3D2 {t : Fin 2 → ℝ} :
    t ∈ s3D2 ↔ α3 ≤ t 0 ∧ t 0 < d03 ∧ hRoot ≤ t 1 ∧ t 1 < α3 := by
  simp only [s3D2, extendDomain, singleDomain, constCut, Set.mem_ofPred_eq, Fin.init]
  exact and_assoc

/-- Density bound of the `S₃` tree. -/
noncomputable def s3TreeDensity : ℝ :=
  upperDensity (singleDomain α3 d03) (constCut hRoot) (fun t => singleCap (t 0))
    - lowerDensity s3D2 lastCut s3Cap2

/-- Lowering the cutoff keeps a cap legal (`slotBound` only grows with `z`). -/
theorem capLegal_mono_z {r : ℕ} {t : Fin r → ℝ} {z z' T : ℝ} (hz : z' ≤ z)
    (ht : ∀ i, 0 ≤ t i) (_hz' : 0 ≤ z') (h : CapLegal t z T) : CapLegal t z' T := by
  rcases h with h | ⟨h3, hsq, hr | ⟨h0, hmu, hw⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨h3, hsq, Or.inl hr⟩
  · refine Or.inr ⟨h3, hsq, Or.inr ⟨h0, hmu, hw.trans (capW_anti ?_ ?_ ?_)⟩⟩
    · unfold slotBound; split_ifs <;> linarith
    · unfold slotBound; split_ifs <;> linarith
    · linarith [ht ⟨0, h0⟩]

theorem s3Data1_exists : ∃ M : MarkedData 1, M.D = singleDomain α3 d03 ∧
    M.z = constCut hRoot ∧ M.T = (fun t => singleCap (t 0)) ∧ UpperDraftHyp M := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  refine ⟨{
    D := singleDomain α3 d03
    z := constCut hRoot
    T := fun t => singleCap (t 0)
    h := hRoot
    h_pos := hh
    measurableSet_D := measurableSet_singleDomain _ _
    bounded_D := singleDomain_bounded _ _
    frontier_null := frontier_singleDomain_null _ _
    measurable_z := measurable_const
    continuousOn_z := continuousOn_const
    walls := singleCap_walls _ _
    measurable_T := measurable_singleCap
    bounded_T := ⟨1, fun t _ => by
      have h1 := half_le_singleCap (t 0)
      have h2 := singleCap_lt (t 0)
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    decreasing := fun t _ i j hij => by
      exfalso
      have hi := i.isLt
      have hj := j.isLt
      have : i.val < j.val := hij
      omega
    marks_ge := fun t ht i => by
      rw [Subsingleton.elim i 0]
      have := ht.1; norm_num [α3, hRoot] at this ⊢; linarith
    marks_le := fun t ht i => by
      rw [Subsingleton.elim i 0]
      have := ht.2; norm_num [d03] at this ⊢; linarith
    cutoff_ge := fun _ _ => le_rfl
    cutoff_le := fun t ht i => by
      rw [Subsingleton.elim i 0]
      have := ht.1; simp only [constCut]; norm_num [α3, hRoot] at this ⊢; linarith
    legal := fun t ht => capLegal_mono_z (by simp only [constCut]; norm_num [hRoot])
      (fun i => by rw [Subsingleton.elim i 0]; have := ht.1; norm_num [α3] at this; linarith)
      (by simp only [constCut]; norm_num [hRoot])
      (singleCap_legal t (by have := ht.1; norm_num [α3] at this; linarith)) },
    rfl, rfl, rfl, upperDraftHyp_of_bv ⟨1 / 10, by norm_num, fun t ht => ?_⟩⟩
  have hc := half_le_singleCap (t 0)
  have hlt : t 0 < d03 := ht.2
  change (1 + 1 / 10) * hRoot ≤ singleCap (t 0) - ∑ i, t i ∧
    (1 + 1 / 10) * hRoot + ∑ i, t i + 1 / 10 ≤ 1 / 2
  rw [Fin.sum_univ_one]
  norm_num [hRoot, d03] at hlt ⊢
  constructor <;> linarith

noncomputable def singleCapPW {n : ℕ} (a : Aff n) : PW fun x => singleCap (a.eval x) :=
  (PW.ite_lt (PW.ofAff (a.lin 2 0)) ((PW.capV1' a).max (PW.ofAff (Aff.const (1 / 2))))
    ((PW.capV1' a).max (PW.ofAff (Aff.const (1 / 2)))) (PW.ofAff (Aff.const (1 / 2)))).congr
    fun x => by simp [singleCap]

noncomputable def s3Cap2PW : PW s3Cap2 :=
  (((singleCapPW (Aff.coord 0 : Aff 2)).max (PW.capV1' (Aff.coord 1))).max
    ((PW.capV1' ((Aff.coord 0).add (Aff.coord 1))).max
      (PW.capW' (Aff.coord 0) (Aff.coord 1) (Aff.coord 1)))).congr
    fun x => by simp [s3Cap2]

theorem s3Cap2W_good : ∀ p ∈ s3Cap2PW.W, Aff.Good p := by
  unfold s3Cap2PW singleCapPW
  pw_good

theorem s3D2_eq : s3D2 =
    {x | (Aff.const α3 : Aff 2).eval x ≤ (Aff.coord 0).eval x} ∩
    {x | (Aff.coord 0 : Aff 2).eval x < (Aff.const d03).eval x} ∩
    {x | (Aff.const hRoot : Aff 2).eval x ≤ (Aff.coord 1).eval x} ∩
    {x | (Aff.coord 1 : Aff 2).eval x < (Aff.const α3).eval x} := by
  ext t
  simp only [Set.mem_inter_iff, mem_s3D2, Set.mem_ofPred_eq, Aff.eval_coord, Aff.eval_const]
  tauto

theorem measurableSet_s3D2 : MeasurableSet s3D2 := by
  rw [s3D2_eq]
  have mo := fun a : Aff 2 => (PW.ofAff a).meas
  exact (((measurableSet_le (mo _) (mo _)).inter (measurableSet_lt (mo _) (mo _))).inter
    (measurableSet_le (mo _) (mo _))).inter (measurableSet_lt (mo _) (mo _))

theorem frontier_s3D2_null : volume (frontier s3D2) = 0 := by
  rw [s3D2_eq]
  have k : ∀ (c : ℝ) (j : Fin 2), ∃ i, (Aff.const c : Aff 2).c i ≠ (Aff.coord j : Aff 2).c i :=
    fun c j => ⟨j, by simp [Aff.coord, Aff.const]⟩
  have k' : ∀ (c : ℝ) (j : Fin 2), ∃ i, (Aff.coord j : Aff 2).c i ≠ (Aff.const c : Aff 2).c i :=
    fun c j => ⟨j, by simp [Aff.coord, Aff.const]⟩
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (volume_frontier_aff_lt _ _ (k' _ _)))
  refine measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null ?_ (volume_frontier_aff_le _ _ (k _ _)))
  exact measure_mono_null (frontier_inter_subset' _ _)
    (measure_union_null (volume_frontier_aff_le _ _ (k _ _)) (volume_frontier_aff_lt _ _ (k' _ _)))

theorem bounded_s3D2 : Bornology.IsBounded s3D2 := by
  refine (Metric.isBounded_Icc (0 : Fin 2 → ℝ) 1).subset fun t ht => ?_
  obtain ⟨a, b, c, d⟩ := mem_s3D2.mp ht
  norm_num [α3, d03, hRoot] at a b c d
  constructor <;> intro i <;> fin_cases i
  all_goals first
    | (show (0 : ℝ) ≤ t 0; linarith) | (show (0 : ℝ) ≤ t 1; linarith)
    | (show t 0 ≤ 1; linarith) | (show t 1 ≤ 1; linarith)

theorem s3Cap2_legal (t : Fin 2 → ℝ) (ht : t ∈ s3D2) : CapLegal t (lastCut t) (s3Cap2 t) := by
  obtain ⟨a, b, c, d⟩ := mem_s3D2.mp ht
  norm_num [α3, d03, hRoot] at a b c d
  have hsq : ∀ T, 1 / 2 < T → MarkSquares t T := fun T hT =>
    markSquares_two (by linarith) (by linarith)
  have hmu : t ⟨0, two_pos⟩ < mu := by show t 0 < mu; norm_num [mu]; linarith
  unfold s3Cap2
  refine capLegal_max (capLegal_max ?_ ?_) (capLegal_max ?_ ?_)
  · unfold singleCap
    split_ifs with h
    · rcases le_total (capV1 (t 0)) (1 / 2) with hv | hv
      · rw [max_eq_right hv]; exact Or.inl le_rfl
      · rw [max_eq_left hv]
        exact capLegal_of (capV1_lt _) hsq fun _ =>
          Or.inl (subsetRule_zero le_rfl (by linarith [three_mul_lt_capV1 (x := t 0) (by linarith)]))
    · exact Or.inl le_rfl
  · exact capLegal_of (capV1_lt _) hsq fun hA => Or.inl (subsetRule_one le_rfl (by linarith))
  · exact capLegal_of (capV1_lt _) hsq fun _ => Or.inl (subsetRule_univ le_rfl)
  · refine capLegal_of (capW_lt (by linarith)) hsq fun _ => Or.inr ⟨two_pos, hmu, ?_⟩
    simp [slotBound, lastCut]

theorem s3Cap2_bounds (t : Fin 2 → ℝ) (ht : t ∈ s3D2) : |s3Cap2 t| ≤ 1 := by
  obtain ⟨a, b, c, d⟩ := mem_s3D2.mp ht
  norm_num [α3, d03, hRoot] at a b c d
  have h1 := half_le_singleCap (t 0)
  have h2 : s3Cap2 t < 3 / 5 := max_lt (max_lt (singleCap_lt _) (capV1_lt _))
    (max_lt (capV1_lt _) (capW_lt (by linarith)))
  have h3 : singleCap (t 0) ≤ s3Cap2 t := (le_max_left _ _).trans (le_max_left _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem s3Data2_exists : ∃ M : MarkedData 2, M.D = s3D2 ∧ M.z = lastCut ∧ M.T = s3Cap2 := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have mem := fun t (ht : t ∈ s3D2) => mem_s3D2.mp ht
  refine ⟨{
    D := s3D2
    z := lastCut
    T := s3Cap2
    h := hRoot
    h_pos := hh
    measurableSet_D := measurableSet_s3D2
    bounded_D := bounded_s3D2
    frontier_null := frontier_s3D2_null
    measurable_z := (continuous_apply _).measurable
    continuousOn_z := (continuous_apply _).continuousOn
    walls := ⟨wallSet s3Cap2PW.W, isClosed_wallSet _, volume_wallSet _ s3Cap2W_good,
      fun x hx => (s3Cap2PW.cont x hx.2).continuousWithinAt⟩
    measurable_T := s3Cap2PW.meas
    bounded_T := ⟨1, s3Cap2_bounds⟩
    decreasing := fun t ht => by
      obtain ⟨a, b, c, d⟩ := mem t ht
      refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
      fin_cases i
      show t 1 < t 0
      norm_num [α3] at a d
      linarith
    marks_ge := fun t ht i => by
      obtain ⟨a, b, c, d⟩ := mem t ht
      norm_num [α3, hRoot] at a c ⊢
      fin_cases i
      · show 1 / 500 ≤ t 0; linarith
      · show 1 / 500 ≤ t 1; linarith
    marks_le := fun t ht i => by
      obtain ⟨a, b, c, d⟩ := mem t ht
      norm_num [d03, α3] at b d
      fin_cases i
      · show t 0 ≤ 1; linarith
      · show t 1 ≤ 1; linarith
    cutoff_ge := fun t ht => (mem t ht).2.2.1
    cutoff_le := fun t ht i => by
      obtain ⟨a, b, c, d⟩ := mem t ht
      norm_num [α3] at a d
      fin_cases i
      · show t 1 ≤ t 0; linarith
      · exact le_rfl
    legal := s3Cap2_legal }, rfl, rfl, rfl⟩

theorem s3Tree_transfer (hT : MarkedTransferDraft) :
    AsymptoticUpper (markedNormalized 1 (singleDomain α3 d03) (constCut α3)) s3TreeDensity := by
  obtain ⟨M1, hD1, hz1, hT1, hm1⟩ := s3Data1_exists
  obtain ⟨M2, hD2, hz2, hT2⟩ := s3Data2_exists
  have k1 := (hT 1 M1).2 hm1
  have k2 := (hT 2 M2).1
  rw [hD1, hz1, hT1] at k1
  rw [hD2, hz2, hT2] at k2
  refine asymptoticUpper_sub (fun N hN => ?_) k1 k2
  have e := markedNormalized_buchstab hN (singleDomain α3 d03) (constCut α3) hRoot
    (fun _ _ => by simp only [constCut]; norm_num [hRoot, α3]) (fun t ht i => by
      rw [Subsingleton.elim i 0]; exact ht.1)
  unfold s3D2
  linarith

theorem asymptoticUpper_mono_const {f : ℕ → ℝ} {a b : ℝ} (hf : AsymptoticUpper f a)
    (hab : a ≤ b) : AsymptoticUpper f b := by
  intro ε hε
  obtain ⟨n, hn⟩ := hf ε hε
  exact ⟨n, fun N hN he => by linarith [hn N hN he]⟩

end Goldbach1745928.V7.Weight
