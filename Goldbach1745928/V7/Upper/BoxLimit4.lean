import Goldbach1745928.V7.Upper.BoxLimit3

/-!
# V7 §4, limit of the four-mark density: the reference and collapse identities
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer Sieve

theorem markedDensity_fin0 (Φ : ℝ → ℝ) (a T : ℝ) :
    markedDensity Φ (univ : Set (Fin 0 → ℝ)) (fun _ => a) (fun _ => T) = 4 * (Φ (T / a) / a) := by
  unfold markedDensity
  rw [Measure.restrict_univ,
    show (volume : Measure (Fin 0 → ℝ)) = Measure.dirac isEmptyElim from Measure.pi_of_empty _ _,
    integral_dirac]
  simp

theorem oneD_eq (h ρ' : ℝ) : oneD h ρ' = descD (univ : Set (Fin 0 → ℝ)) h (fun _ => ρ') := by
  ext t; simp [oneD, descD]

theorem twoD_eq (h ρ' : ℝ) : twoD h ρ' = descD (oneD h ρ') h (fun x => x 0) := by
  ext t; simp only [twoD, descD, oneD, mem_ofPred_eq, Fin.init]
  change _ ↔ (h ≤ t 0 ∧ t 0 < ρ') ∧ h ≤ t 1 ∧ t 1 < t 0
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨⟨by linarith, c⟩, a, b⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨c, d, b⟩

theorem threeD_eq (h ρ' : ℝ) : threeD h ρ' = descD (twoD h ρ') h (fun x => x 1) := by
  ext t; simp only [threeD, descD, twoD, mem_ofPred_eq, Fin.init]
  change _ ↔ (h ≤ t 1 ∧ t 1 < t 0 ∧ t 0 < ρ') ∧ h ≤ t 2 ∧ t 2 < t 1
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨by linarith, c, d⟩, a, b⟩
  · rintro ⟨⟨a, b, c⟩, d, e⟩; exact ⟨d, e, b, c⟩

theorem fourD_eq_descD (h ρ' ε : ℝ) :
    fourD h ρ' ε = descD (threeD h ρ' ∩ expandSet ε) h (fun x => x 2) := rfl

theorem univ_sub_hbox (h : ℝ) : (univ : Set (Fin 0 → ℝ)) ⊆ hbox 0 h :=
  fun _ _ => mem_hbox.2 fun i => Fin.elim0 i

theorem continuous_gapW1 : Continuous gapW1 := by unfold gapW1; fun_prop
theorem continuous_gapW2 : Continuous gapW2 := by unfold gapW2; fun_prop
theorem continuous_gap13 : Continuous gap13 := by
  unfold gap13; exact (continuous_vCap.comp (by fun_prop)).sub (by fun_prop)
theorem continuous_gap23 : Continuous gap23 := by
  unfold gap23; exact (continuous_vCap.comp (by fun_prop)).sub (by fun_prop)

theorem expandSet_le {ε : ℝ} {t : Fin 3 → ℝ} (ht : t ∈ expandSet ε) :
    t 0 + t 1 + 3 * t 2 + ε ≤ T3v t := expandSet_subset ε ht

section sets
variable {h ρ' : ℝ}

theorem bl_measurableSet_oneD : MeasurableSet (oneD h ρ') := by
  rw [oneD_eq]; exact measurableSet_descD MeasurableSet.univ h measurable_const

theorem bl_measurableSet_twoD : MeasurableSet (twoD h ρ') := by
  rw [twoD_eq]; exact measurableSet_descD bl_measurableSet_oneD h (measurable_pi_apply _)

theorem measurableSet_threeD : MeasurableSet (threeD h ρ') := by
  rw [threeD_eq]; exact measurableSet_descD bl_measurableSet_twoD h (measurable_pi_apply _)

theorem measurableSet_fourD (ε : ℝ) : MeasurableSet (fourD h ρ' ε) := by
  rw [fourD_eq_descD]
  exact measurableSet_descD (measurableSet_threeD.inter (measurableSet_expandSet ε)) h
    (measurable_pi_apply _)

variable (hρ : ρ' ≤ 1)
include hρ

theorem oneD_sub : oneD h ρ' ⊆ hbox 1 h := by
  rw [oneD_eq]; exact descD_sub_hbox (univ_sub_hbox h) fun _ _ => hρ

theorem twoD_sub : twoD h ρ' ⊆ hbox 2 h := by
  rw [twoD_eq]
  exact descD_sub_hbox (oneD_sub hρ) fun x hx => (mem_hbox.1 (oneD_sub hρ hx) 0).2

theorem threeD_sub : threeD h ρ' ⊆ hbox 3 h := by
  rw [threeD_eq]
  exact descD_sub_hbox (twoD_sub hρ) fun x hx => (mem_hbox.1 (twoD_sub hρ hx) 1).2

theorem fourD_sub (ε : ℝ) : fourD h ρ' ε ⊆ hbox 4 h := by
  rw [fourD_eq_descD]
  exact descD_sub_hbox ((inter_subset_left).trans (threeD_sub hρ))
    fun x hx => (mem_hbox.1 (threeD_sub hρ hx.1) 2).2

end sets

theorem three_rho_lt : 3 * ρU < ΘU := by norm_num [ρU, ΘU]

/-- The reference expansion at cap `Θ` through two marks (three uses of (B)). -/
theorem reference_identity {h ρ' : ℝ} (hh : 0 < h) (hhρ : h ≤ ρ') (hρ : ρ' < ρU) :
    markedDensity Ft (univ : Set (Fin 0 → ℝ)) (fun _ => h) (fun _ => ΘU) -
      markedDensity vf (oneD h ρ') (fun _ => h) (fun _ => ΘU) +
      markedDensity Ft (twoD h ρ') (fun _ => h) (fun _ => ΘU) -
      markedDensity vf (threeD h ρ') (fun t => t 2) (fun _ => ΘU) = 4 * (Ft (ΘU / ρ') / ρ') := by
  have h3 := three_rho_lt
  have hρ1 : ρ' ≤ 1 := by unfold ρU at hρ; linarith
  have D1 : markedDensity Ft (univ : Set (Fin 0 → ℝ)) (fun _ => h) (fun _ => ΘU) -
      markedDensity Ft (univ : Set (Fin 0 → ℝ)) (fun _ => ρ') (fun _ => ΘU) =
      markedDensity vf (oneD h ρ') (fun t => t 0) (fun _ => ΘU) := by
    rw [oneD_eq]
    refine descent zero_le_one continuous_Ft continuous_vf abs_Ft_le abs_vf_le
      (fun s hs => hasDerivAt_mul_Ft hs) hh MeasurableSet.univ (univ_sub_hbox h)
      measurable_const measurable_const (fun _ _ => ⟨hhρ, hρ1⟩) fun x _ u hu1 hu2 => ?_
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    rw [lt_div_iff₀ (by linarith)]; linarith
  have D2 : markedDensity vf (oneD h ρ') (fun _ => h) (fun _ => ΘU) -
      markedDensity vf (oneD h ρ') (fun t => t 0) (fun _ => ΘU) =
      markedDensity Ft (twoD h ρ') (fun t => t 1) (fun _ => ΘU) := by
    rw [twoD_eq]
    refine descent zero_le_two continuous_vf continuous_Ft abs_vf_le abs_Ft_le
      (fun s hs => hasDerivAt_mul_vf' hs) hh bl_measurableSet_oneD (oneD_sub hρ1)
      (measurable_pi_apply _) measurable_const
      (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) fun x hx u hu1 hu2 => ?_
    simp only [Fin.sum_univ_one]
    rw [lt_div_iff₀ (by linarith)]; linarith [hx.2]
  have D3 : markedDensity Ft (twoD h ρ') (fun _ => h) (fun _ => ΘU) -
      markedDensity Ft (twoD h ρ') (fun t => t 1) (fun _ => ΘU) =
      markedDensity vf (threeD h ρ') (fun t => t 2) (fun _ => ΘU) := by
    rw [threeD_eq]
    refine descent zero_le_one continuous_Ft continuous_vf abs_Ft_le abs_vf_le
      (fun s hs => hasDerivAt_mul_Ft hs) hh bl_measurableSet_twoD (twoD_sub hρ1)
      (measurable_pi_apply _) measurable_const
      (fun x hx => ⟨hx.1, by linarith [hx.2.1, hx.2.2]⟩) fun x hx u hu1 hu2 => ?_
    simp only [Fin.sum_univ_two]
    rw [lt_div_iff₀ (by linarith)]; linarith [hx.2.1, hx.2.2]
  rw [markedDensity_fin0, markedDensity_fin0] at D1
  rw [markedDensity_fin0]
  linarith

/-- Collapse of the expanded three-mark lower with its default fourth children. -/
theorem collapse_identity {h ρ' ε : ℝ} (hh : 0 < h) (hρ1 : ρ' ≤ 1) (hε : 0 < ε) :
    markedDensity vf (threeD h ρ' ∩ expandSet ε) (fun _ => h) T3v -
      markedDensity vf (threeD h ρ' ∩ expandSet ε) (fun t => t 2) T3v =
      markedDensity Ft (fourD h ρ' ε) (fun t => t 3) (fun t => T3v (init3 t)) := by
  rw [fourD_eq_descD]
  refine descent zero_le_two continuous_vf continuous_Ft abs_vf_le abs_Ft_le
    (fun s hs => hasDerivAt_mul_vf' hs) hh
    (measurableSet_threeD.inter (measurableSet_expandSet ε))
    ((inter_subset_left).trans (threeD_sub hρ1))
    (measurable_pi_apply _) measurable_T3v
    (fun x hx => ⟨hx.1.1, (mem_hbox.1 (threeD_sub hρ1 hx.1) 2).2⟩) fun x hx u hu1 hu2 => ?_
  have hE := expandSet_le hx.2
  simp only [Fin.sum_univ_three]
  rw [lt_div_iff₀ (by linarith)]; linarith

end Goldbach1745928.V7.Upper
