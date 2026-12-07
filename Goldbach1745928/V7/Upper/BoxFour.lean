import Goldbach1745928.V7.Upper.BoxTermDefs
import Goldbach1745928.V7.Upper.BoxLegal
import Goldbach1745928.V7.Upper.BoxWalls

/-!
# V7 §4: the four-mark term (cells of `four_endpoint.py` and the default cap)

Pointwise facts and legality for `fourTerm`: on a selected open cell the cap is
the constant `c` of the cell; elsewhere it is the default `T₃`, legal uniformly
because `expandSet ε` keeps slack `ε` from the walls of `T₃`.
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer ModulusFactorization

theorem init3_apply (t : Fin 4 → ℝ) (i : Fin 3) : init3 t i = t i.castSucc := rfl

theorem mem_fourD {h ρ' ε : ℝ} {t : Fin 4 → ℝ} (ht : t ∈ fourD h ρ' ε) :
    h ≤ t 3 ∧ t 3 < t 2 ∧ t 2 < t 1 ∧ t 1 < t 0 ∧ t 0 < ρ' ∧
      t 0 + t 1 + 3 * t 2 + ε ≤ T3v (init3 t) ∧ init3 t ∈ expandSet ε := by
  obtain ⟨⟨⟨h1, h2, h3, h4⟩, hE⟩, h5, h6⟩ := ht
  have := expandSet_subset ε hE
  exact ⟨h5, h6, h2, h3, h4, this, hE⟩

theorem FourthBox.Valid.facts {b : FourthBox} (hb : b.Valid) {t : Fin 4 → ℝ}
    (ht : t ∈ Set.Icc b.lo b.hi) :
    0 < b.m ∧ t 0 + t 1 + 3 * t 2 + b.m ≤ T3Cap (t 0) (t 1) (t 2) ∧
      T3Cap (t 0) (t 1) (t 2) + b.m ≤ vCap (∑ i ∈ b.I, t i) ∧
      ∀ j ∉ b.I, (∑ i ∈ b.I, t i) +
        (∑ i ∈ Finset.univ.filter (fun i => i < j ∧ i ∉ b.I), t i) + 2 * t j + b.m ≤
          vCap (∑ i ∈ b.I, t i) := by
  obtain ⟨_, _, _, _, _, _, _, hm, hall⟩ := hb
  exact ⟨hm, hall t ht⟩

section Cells

variable {g : FourthMark} {bs : List FourthBox}
  (hC : g.C = ⋃ b ∈ bs, b.cell)
  (hT4 : ∀ b ∈ bs, ∀ t ∈ b.cell, g.T4 t = vCap (∑ i ∈ b.I, t i))
include hC hT4

theorem T4v_cell {b : FourthBox} (hb : b ∈ bs) {t : Fin 4 → ℝ} (ht : t ∈ b.cell) :
    T4v g t = vCap (∑ i ∈ b.I, t i) := by
  have hmem : t ∈ g.C := by rw [hC]; exact Set.mem_biUnion hb ht
  unfold T4v; rw [if_pos hmem]; exact hT4 b hb t ht

theorem T4v_off {t : Fin 4 → ℝ} (ht : t ∉ ⋃ b ∈ bs, b.cell) :
    T4v g t = T3v (init3 t) := by
  unfold T4v; rw [if_neg (by rw [hC]; exact ht)]

theorem T3v_le_T4v (hbs : ∀ b ∈ bs, b.Valid) (t : Fin 4 → ℝ) :
    T3v (init3 t) ≤ T4v g t := by
  by_cases ht : t ∈ ⋃ b ∈ bs, b.cell
  · obtain ⟨b, hb, htb⟩ := Set.mem_iUnion₂.mp ht
    rw [T4v_cell hC hT4 hb htb]
    obtain ⟨h0, -, h2, -⟩ := (hbs b hb).facts (FourthBox.cell_subset_Icc _ htb)
    have e : T3v (init3 t) = T3Cap (t 0) (t 1) (t 2) := rfl
    rw [e]; linarith
  · rw [T4v_off hC hT4 ht]

end Cells

/-- Uniform pointwise legality of the default fourth level `T₃ - λ` on `fourD`. -/
theorem legal_four_T3 {h ρ' ε : ℝ} (hρ : ρ' < ρU) (h0 : 0 < h) {k : ℕ} {upper : Bool}
    {t : Fin 4 → ℝ} (ht : t ∈ fourD h ρ' ε) {lam : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1 / 100)
    (hlh : 2 * lam ≤ h) (hlc : lam ≤ 5 / 2 * (ρU - ρ')) (hlε : lam ≤ ε) :
    LegalUpTo (δof lam) k upper (T3v (init3 t) - lam) (List.ofFn t) (t 3) := by
  obtain ⟨h1, h2, h3, h4, h5, hT, hE⟩ := mem_fourD ht
  obtain ⟨-, -, g13, g23, -⟩ := (expandSet_sub_raw ε hE).2
  have hv3 := vCap_sub_three (t := t 0) (by linarith)
  have hvT := vCap_le_T3Cap (t 0) (t 1) (t 2)
  have hT' : T3v (init3 t) = T3Cap (t 0) (t 1) (t 2) := rfl
  rw [hT'] at hT ⊢
  have d : T3Data (t 0) (t 1) (t 2) lam := by
    refine ⟨by linarith, h3, h4, by linarith, hl, hl1, by linarith, fun ha => ?_, fun ha => ?_⟩
    · have : 0 ≤ gap13 (init3 t) := by
        unfold gap13; simp only [init3_apply]; exact sub_nonneg.mpr ha
      rw [abs_of_nonneg this] at g13
      have g' : ε ≤ vCap (t 0 + t 2) - (t 0 + 2 * t 1 + t 2) := g13
      linarith
    · have : 0 ≤ gap23 (init3 t) := by
        unfold gap23; simp only [init3_apply]; exact sub_nonneg.mpr ha
      rw [abs_of_nonneg this] at g23
      have g' : ε ≤ vCap (t 1 + t 2) - (2 * t 0 + t 1 + t 2) := g23
      linarith
  have e : List.ofFn t = [t 0, t 1, t 2, t 3] := by simp [List.ofFn_succ]
  rw [e]
  refine legal_T3 (ts := [t 3]) d (by linarith) h2.le (by simp; linarith) ?_
  exact ⟨by simp only [id]; linarith, by simp only [id]; linarith, by simp only [id]; linarith,
    by simp only [id]; linarith, trivial⟩

/-- Perturbed form of `legal_four_T3`: level `T₃ - λ` at the base point `t ∈ fourD`, marks
`t'` within `η ≤ λ/16`, residual cutoff `zc ≤ t₃ + λ/4` (third coordinate `t 2`). -/
theorem legal_four_T3_perturb {h ρ' ε : ℝ} (hρ : ρ' < ρU) (h0 : 0 < h) {k : ℕ}
    {upper : Bool} {t t' : Fin 4 → ℝ} (ht : t ∈ fourD h ρ' ε) {lam η zc : ℝ} (hl : 0 < lam)
    (hl1 : 2 * lam ≤ 1 / 100) (hlh : 4 * lam ≤ h) (hlc : 2 * lam ≤ 5 / 2 * (ρU - ρ'))
    (hlε : 2 * lam ≤ ε) (hη : 0 ≤ η) (hηl : η ≤ lam / 16) (hc : ∀ i, |t' i - t i| ≤ η)
    (hzc : zc ≤ t 2 + lam / 4) :
    LegalUpTo (δof lam) k upper (T3v (init3 t) - lam) (List.ofFn t') zc := by
  obtain ⟨h1, h2, h3, h4, h5, hT, hE⟩ := mem_fourD ht
  obtain ⟨-, -, g13, g23, -⟩ := (expandSet_sub_raw ε hE).2
  have hv3 := vCap_sub_three (t := t 0) (by linarith)
  have hvT := vCap_le_T3Cap (t 0) (t 1) (t 2)
  have hT' : T3v (init3 t) = T3Cap (t 0) (t 1) (t 2) := rfl
  rw [hT'] at hT ⊢
  have d : T3Data (t 0) (t 1) (t 2) (2 * lam) := by
    refine ⟨by linarith, h3, h4, by linarith, by linarith, hl1, by linarith, fun ha => ?_,
      fun ha => ?_⟩
    · have : 0 ≤ gap13 (init3 t) := by
        unfold gap13; simp only [init3_apply]; exact sub_nonneg.mpr ha
      rw [abs_of_nonneg this] at g13
      have g' : ε ≤ vCap (t 0 + t 2) - (t 0 + 2 * t 1 + t 2) := g13
      linarith
    · have : 0 ≤ gap23 (init3 t) := by
        unfold gap23; simp only [init3_apply]; exact sub_nonneg.mpr ha
      rw [abs_of_nonneg this] at g23
      have g' : ε ≤ vCap (t 1 + t 2) - (2 * t 0 + t 1 + t 2) := g23
      linarith
  have a0 := abs_le.mp (hc 0)
  have a1 := abs_le.mp (hc 1)
  have a2 := abs_le.mp (hc 2)
  have a3 := abs_le.mp (hc 3)
  have e : List.ofFn t' = [t' 0, t' 1, t' 2, t' 3] := by simp [List.ofFn_succ]
  rw [e]
  refine legal_T3_perturb (ts := [t' 3]) d hη hηl (hc 0) (hc 1) (hc 2) hzc
    (by simp; linarith) ?_
  exact ⟨by simp only [id]; linarith, by simp only [id]; linarith, by simp only [id]; linarith,
    by simp only [id]; linarith, trivial⟩

theorem sum_perturb4 (S : Finset (Fin 4)) {t t' : Fin 4 → ℝ} {η : ℝ}
    (hc : ∀ i, |t' i - t i| ≤ η) : |∑ i ∈ S, t' i - ∑ i ∈ S, t i| ≤ 4 * η := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ i ∈ S, |t' i - t i| ≤ ∑ _i ∈ S, η := Finset.sum_le_sum fun i _ => hc i
  have h2 : (S.card : ℝ) ≤ 4 := by
    have := Finset.card_le_univ S; simp at this; exact_mod_cast this
  have h0 : 0 ≤ η := (abs_nonneg _).trans (hc 0)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  nlinarith

theorem squareTests_four {c : ℝ} {t : Fin 4 → ℝ} (h0 : 2 * t 0 ≤ c) (h1 : t 0 + 2 * t 1 ≤ c)
    (h2 : t 0 + t 1 + 2 * t 2 ≤ c) (h3 : t 0 + t 1 + t 2 + 2 * t 3 ≤ c) :
    SquareTests id c (List.ofFn t) := by
  rw [squareTests_ofFn_iff]
  intro j
  fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_four, Fin.lt_def] <;> linarith

/-- Local legality of the cap `v(s_I)` of an open cell. -/
theorem legal_cell_near {h : ℝ} (h0 : 0 < h) {k : ℕ} {upper : Bool} {b : FourthBox}
    (hb : b.Valid) {z : (Fin 4 → ℝ) → ℝ} {t : Fin 4 → ℝ} (ht : t ∈ b.cell) :
    LegalNear k upper z (vCap (∑ i ∈ b.I, t i)) t := by
  intro lam hlam
  set T₀ := vCap (∑ i ∈ b.I, t i) with hT₀
  obtain ⟨hm0, -, -, hcomp0⟩ := hb.facts (FourthBox.cell_subset_Icc _ ht)
  set lam' := min lam (min (1 / 100) (min h (b.m / 2))) with hlam'
  have hl0 : 0 < lam' := lt_min hlam (lt_min (by norm_num) (lt_min h0 (by linarith)))
  have hll : lam' ≤ lam := min_le_left _ _
  have hl1 : lam' ≤ 1 / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have hlm : lam' ≤ b.m / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _))
  set r := min (b.m / 40) (lam' / 16) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨δof (lam' / 2), δof_pos (half_pos hl0), b.cell ∩ Metric.ball t r,
    Filter.inter_mem (b.isOpen_cell.mem_nhds ht) (Metric.ball_mem_nhds t hr0),
    fun δ hδ hδ₀ t' ⟨hcell, hball⟩ => ?_⟩
  have hc : ∀ i, |t' i - t i| ≤ r := fun i =>
    (coord_lt_of_mem_ball hr0 hball i).le
  have hrm : r ≤ b.m / 40 := min_le_left _ _
  have hrl : r ≤ lam' / 16 := min_le_right _ _
  obtain ⟨-, hPL, hT3v, -⟩ := hb.facts (FourthBox.cell_subset_Icc _ hcell)
  have hI := FourthBox.cell_subset_Icc _ hcell
  obtain ⟨-, hlo3, -, hb32, hb21, hb10, -⟩ := id hb
  have h1 : 0 < t' 3 := hlo3.trans_le (hI.1 3)
  have h2 : t' 3 ≤ t' 2 := (hI.2 3).trans (hb32.trans (hI.1 2))
  have h3 : t' 2 ≤ t' 1 := (hI.2 2).trans (hb21.trans (hI.1 1))
  have h4 : t' 1 ≤ t' 0 := (hI.2 1).trans (hb10.trans (hI.1 0))
  have ht0 : t' 0 ≤ ρU := by
    have e1 := (FourthBox.cell_subset_Icc _ hcell).2 0
    have e2 : b.hi 0 ≤ μU := hb.2.2.2.2.2.2.1
    have e3 : μU ≤ ρU := by norm_num [μU, ρU]
    linarith
  have hv3 := vCap_sub_three (t := t' 0) ht0
  have hvT := vCap_le_T3Cap (t' 0) (t' 1) (t' 2)
  have hv12 := half_le_vCap (t := t' 0) (by linarith) ht0
  have hlip := vCap_lip (∑ i ∈ b.I, t i) (∑ i ∈ b.I, t' i)
  have hlip' := vCap_lip (∑ i ∈ b.I, t' i) (∑ i ∈ b.I, t i)
  have pI : |∑ i ∈ b.I, t' i - ∑ i ∈ b.I, t i| ≤ 4 * r := sum_perturb4 b.I hc
  have pI' : |∑ i ∈ b.I, t i - ∑ i ∈ b.I, t' i| ≤ 4 * r := by rwa [abs_sub_comm]
  have hcap' : T₀ - lam' / 2 ≤ vCap (∑ i ∈ b.I, t' i) := by rw [hT₀]; linarith
  have hT₀' : vCap (∑ i ∈ b.I, t' i) - 8 * r ≤ T₀ := by rw [hT₀]; linarith
  refine (legal_cell (c := T₀ - lam' / 2) (half_pos hl0) (by linarith) (by linarith) hcap' ?_
    fun j hj => ?_).mono (by linarith) δ hδ hδ₀
  · apply squareTests_four <;> linarith
  · have hj := hcomp0 j hj
    have p1 := abs_le.mp pI
    have p2 := abs_le.mp (sum_perturb4 (Finset.univ.filter (fun i => i < j ∧ i ∉ b.I)) hc)
    have p3 := abs_le.mp (hc j)
    linarith

theorem continuousAt_T4v {g : FourthMark} {bs : List FourthBox}
    (hC : g.C = ⋃ b ∈ bs, b.cell) (hT4 : ∀ b ∈ bs, ∀ t ∈ b.cell, g.T4 t = vCap (∑ i ∈ b.I, t i))
    {t : Fin 4 → ℝ} (ht : t ∉ W4 bs) : ContinuousAt (T4v g) t := by
  classical
  simp only [W4, Set.mem_union, Set.mem_setOf_eq, not_or, Set.mem_iUnion, not_exists] at ht
  obtain ⟨hW3, hfr⟩ := ht
  by_cases hcell : t ∈ ⋃ b ∈ bs, b.cell
  · obtain ⟨b, hb, htb⟩ := Set.mem_iUnion₂.mp hcell
    refine ((w_continuous_vCap.comp (continuous_finsetSum b.I fun i _ =>
      continuous_apply i)).continuousAt (x := t)).congr ?_
    filter_upwards [b.isOpen_cell.mem_nhds htb] with s hs
    exact (T4v_cell hC hT4 hb hs).symm
  · have hK : IsClosed (⋃ b ∈ bs, closure b.cell) := by
      have := isClosed_biUnion_finset (s := bs.toFinset) (f := fun b => closure b.cell)
        (fun b _ => isClosed_closure)
      simpa using this
    have htK : t ∉ ⋃ b ∈ bs, closure b.cell := by
      simp only [Set.mem_iUnion, not_exists]
      intro b hb hcl
      have : t ∈ frontier b.cell ∨ t ∈ b.cell := by
        by_cases h' : t ∈ b.cell
        · exact Or.inr h'
        · exact Or.inl ⟨hcl, by rwa [b.isOpen_cell.interior_eq]⟩
      rcases this with h' | h'
      · exact hfr b hb h'
      · exact hcell (Set.mem_iUnion₂.mpr ⟨b, hb, h'⟩)
    have hcont : ContinuousAt (fun s => T3v (init3 s)) t :=
      (continuousAt_T3v hW3).comp w_continuous_init3.continuousAt
    refine hcont.congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds htK] with s hs
    refine (T4v_off hC hT4 fun hs' => hs ?_).symm
    obtain ⟨b, hb, hsb⟩ := Set.mem_iUnion₂.mp hs'
    exact Set.mem_iUnion₂.mpr ⟨b, hb, subset_closure hsb⟩

theorem eventually_T4v_off {g : FourthMark} {bs : List FourthBox}
    (hC : g.C = ⋃ b ∈ bs, b.cell) (hT4 : ∀ b ∈ bs, ∀ t ∈ b.cell, g.T4 t = vCap (∑ i ∈ b.I, t i))
    {t : Fin 4 → ℝ} (ht : t ∉ W4 bs) (hcell : t ∉ ⋃ b ∈ bs, b.cell) :
    ∀ᶠ s in 𝓝 t, T4v g s = T3v (init3 s) := by
  classical
  simp only [W4, Set.mem_union, Set.mem_setOf_eq, not_or, Set.mem_iUnion, not_exists] at ht
  obtain ⟨_, hfr⟩ := ht
  have hK : IsClosed (⋃ b ∈ bs, closure b.cell) := by
    have := isClosed_biUnion_finset (s := bs.toFinset) (f := fun b => closure b.cell)
      (fun b _ => isClosed_closure)
    simpa using this
  have htK : t ∉ ⋃ b ∈ bs, closure b.cell := by
    simp only [Set.mem_iUnion, not_exists]
    intro b hb hcl
    by_cases h' : t ∈ b.cell
    · exact hcell (Set.mem_iUnion₂.mpr ⟨b, hb, h'⟩)
    · exact hfr b hb ⟨hcl, by rwa [b.isOpen_cell.interior_eq]⟩
  filter_upwards [hK.isOpen_compl.mem_nhds htK] with s hs
  refine T4v_off hC hT4 fun hs' => hs ?_
  obtain ⟨b, hb, hsb⟩ := Set.mem_iUnion₂.mp hs'
  exact Set.mem_iUnion₂.mpr ⟨b, hb, subset_closure hsb⟩

end Goldbach1745928.V7.Upper
