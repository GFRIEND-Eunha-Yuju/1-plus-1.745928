import Goldbach1745928.V7.Upper.BoxLimit4

/-!
# V7 §4, limit of the four-mark density: splitting off the gain (G4)
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer Sieve

/-- The integrand of (G4). -/
noncomputable def G4int (F : ℝ → ℝ) (g : FourthMark) (t : Fin 4 → ℝ) : ℝ :=
  (F ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2 + t 3)) / t 3) -
    F ((g.T4 t - (t 0 + t 1 + t 2 + t 3)) / t 3)) / (t 0 * t 1 * t 2 * t 3 ^ 2)

theorem G4Gain_eq (F : ℝ → ℝ) (g : FourthMark) : G4Gain F g = 4 * ∫ t in g.C, G4int F g t := rfl

/-- The margins of finitely many valid cells. -/
theorem boxed_margin {g : FourthMark} (hb : g.Boxed) :
    ∃ h₀ > 0, ∃ ε₀ > 0, ∀ t ∈ g.C, h₀ ≤ t 3 ∧ t 0 + t 1 + 3 * t 2 + ε₀ ≤ T3Cap (t 0) (t 1) (t 2) := by
  obtain ⟨bs, hv, -, hC, -⟩ := hb
  rw [hC]
  suffices H : ∀ l : List FourthBox, (∀ b ∈ l, b.Valid) → ∃ h₀ > 0, ∃ ε₀ > 0, ∀ b ∈ l,
      ∀ t ∈ b.cell, h₀ ≤ t 3 ∧ t 0 + t 1 + 3 * t 2 + ε₀ ≤ T3Cap (t 0) (t 1) (t 2) by
    obtain ⟨h₀, hh₀, ε₀, hε₀, H⟩ := H bs hv
    refine ⟨h₀, hh₀, ε₀, hε₀, fun t ht => ?_⟩
    simp only [mem_iUnion] at ht
    obtain ⟨b, hb, ht⟩ := ht
    exact H b hb t ht
  intro l
  induction l with
  | nil => exact fun _ => ⟨1, one_pos, 1, one_pos, by simp⟩
  | cons b l ih =>
    intro hv
    obtain ⟨h₀, hh₀, ε₀, hε₀, H⟩ := ih fun b' hb' => hv b' (by simp [hb'])
    obtain ⟨-, hlo, -, -, -, -, -, hm0, hcell⟩ := hv b (by simp)
    refine ⟨min h₀ (b.lo 3), lt_min hh₀ hlo, min ε₀ b.m,
      lt_min hε₀ hm0, fun b' hb' t ht => ?_⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · have hI := FourthBox.cell_subset_Icc _ ht
      have hT := (hcell t hI).1
      obtain ⟨hlo', hhi'⟩ := hI
      have h0 := hhi' 0; have h1 := hhi' 1; have h2 := hhi' 2; have h3 := hlo' 3
      have hm := min_le_right ε₀ b'.m
      exact ⟨(min_le_right _ _).trans h3, by linarith⟩
    · obtain ⟨a, c⟩ := H b' hb' t ht
      have hm := min_le_left ε₀ b.m
      exact ⟨(min_le_left _ _).trans a, by linarith⟩

/-- Facts on `C₄` used below. -/
theorem C_facts {g : FourthMark} (hg : g.Valid) {h₀ : ℝ}
    (hm : ∀ t ∈ g.C, h₀ ≤ t 3) {t : Fin 4 → ℝ} (ht : t ∈ g.C) :
    h₀ ≤ t 3 ∧ t 3 < t 2 ∧ t 2 < t 1 ∧ t 1 < t 0 ∧ t 0 ≤ μU ∧
      1 < (T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2 + t 3)) / t 3 ∧
      T3Cap (t 0) (t 1) (t 2) < g.T4 t := by
  obtain ⟨p0, p1, p2, p3, p4⟩ := hg.ordered t ht
  have he := hg.expand t ht
  refine ⟨hm t ht, p1, p2, p3, p4, ?_, hg.improves t ht⟩
  rw [lt_div_iff₀ p0]; linarith

theorem C_sub_hbox {g : FourthMark} (hg : g.Valid) {h₀ : ℝ}
    (hm : ∀ t ∈ g.C, h₀ ≤ t 3) : g.C ⊆ hbox 4 h₀ := by
  intro t ht
  obtain ⟨a, b, c, d, e, -⟩ := C_facts hg hm ht
  have : μU ≤ 1 := by norm_num [μU]
  rw [mem_hbox]; intro i
  fin_cases i <;> simp <;> constructor <;> linarith

theorem measurableSet_Ioo_pi (a b : Fin 4 → ℝ) : MeasurableSet (Ioo a b) := by
  have : Ioo a b = Icc a b ∩ ({a}ᶜ ∩ {b}ᶜ) := by
    ext t
    simp only [Set.mem_Ioo, mem_inter_iff, Set.mem_Icc, mem_compl_iff, mem_singleton_iff,
      lt_iff_le_and_ne]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h3⟩, fun e => h2 e.symm, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩; exact ⟨⟨h1, fun e => h2 e.symm⟩, h3, h4⟩
  rw [this]
  exact isClosed_Icc.measurableSet.inter
    ((measurableSet_singleton a).compl.inter (measurableSet_singleton b).compl)

/-- Integrability on `S ∩ C₄` of a bounded function that is measurable on every cell. -/
theorem integrableOn_cells {g : FourthMark} (hb : g.Boxed) {h₀ : ℝ} (hCb : g.C ⊆ hbox 4 h₀)
    {S : Set (Fin 4 → ℝ)} (hS : MeasurableSet S) {φ : (Fin 4 → ℝ) → ℝ} {M : ℝ}
    (hφ : ∀ I : Finset (Fin 4), ∃ ψ : (Fin 4 → ℝ) → ℝ, Measurable ψ ∧
      ∀ t ∈ g.C, g.T4 t = vCap (∑ i ∈ I, t i) → φ t = ψ t)
    (hM : ∀ t ∈ g.C, |φ t| ≤ M) : IntegrableOn φ (S ∩ g.C) := by
  classical
  obtain ⟨bs, -, -, hCeq, hT4⟩ := hb
  have hU : S ∩ g.C = ⋃ b ∈ bs.toFinset, S ∩ b.cell := by
    rw [hCeq]; ext t; simp
  have hcellC : ∀ b ∈ bs, b.cell ⊆ g.C := fun b hb t ht => by
    rw [hCeq]; simp only [mem_iUnion]; exact ⟨b, hb, ht⟩
  rw [hU, integrableOn_finset_iUnion]
  intro b hb
  rw [List.mem_toFinset] at hb
  obtain ⟨ψ, hψm, hψ⟩ := hφ b.I
  have hm : MeasurableSet (S ∩ b.cell) := hS.inter b.measurableSet_cell
  have hsub : S ∩ b.cell ⊆ g.C := inter_subset_right.trans (hcellC b hb)
  have heq : EqOn ψ φ (S ∩ b.cell) := fun t ht =>
    (hψ t (hsub ht) (hT4 b hb t ht.2)).symm
  refine IntegrableOn.congr_fun ?_ heq hm
  refine Measure.integrableOn_of_bounded (M := M)
    ((measure_mono (hsub.trans hCb)).trans_lt (volume_hbox_lt_top 4 h₀)).ne
    hψm.aestronglyMeasurable ?_
  rw [ae_restrict_iff' hm]
  exact Eventually.of_forall fun t ht => by
    rw [Real.norm_eq_abs, heq ht]; exact hM t (hsub ht)

end Goldbach1745928.V7.Upper
