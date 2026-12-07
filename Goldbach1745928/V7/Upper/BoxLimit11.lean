import Goldbach1745928.V7.Upper.BoxLimit10

/-!
# V7 §4, limit of the four-mark density: choice of `h, ρ', ε`
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer Sieve

theorem abs_G4int_le {F f : ℝ → ℝ} (hF : SieveProfiles F f) {g : FourthMark} (hg : g.Valid)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (hm : ∀ t ∈ g.C, h₀ ≤ t 3) {t : Fin 4 → ℝ} (ht : t ∈ g.C) :
    |G4int F g t| ≤ 2 / h₀ ^ (4 + 1) := by
  rw [G4int_eq_on_C hF hg hm ht]
  have := abs_Phi3_on_C hg hm hh₀ ht
  have := abs_Phi4_on_C hg hm hh₀ ht
  calc _ ≤ |Phi3 t| + |mdI Ft (fun t => t 3) (fun _ => g.T4 t) t| := abs_sub _ _
    _ ≤ _ := by rw [show 2 / h₀ ^ (4 + 1) = 1 / h₀ ^ (4 + 1) + 1 / h₀ ^ (4 + 1) by ring]; linarith

/-- The gain over `fourD ∩ C₄` approximates (G4) from below. -/
theorem G4Gain_le {F f : ℝ → ℝ} (hF : SieveProfiles F f) {g : FourthMark} (hg : g.Valid)
    (hb : g.Boxed) {h₀ : ℝ} (hh₀ : 0 < h₀) (hm : ∀ t ∈ g.C, h₀ ≤ t 3) {h ρ' ε δ : ℝ}
    (hv : volume.real (g.C \ fourD h ρ' ε) ≤ δ) :
    G4Gain F g ≤ 4 * (∫ t in fourD h ρ' ε ∩ g.C, G4int F g t) + 4 * (2 / h₀ ^ (4 + 1) * δ) := by
  have hI : IntegrableOn (G4int F g) g.C := by
    simpa using integrableOn_G4int hF hg hm hb hh₀ (S := univ) MeasurableSet.univ
  have e := integral_inter_add_sdiff (measurableSet_fourD (h := h) (ρ' := ρ') ε) hI
  rw [inter_comm] at e
  have hfin : volume (g.C \ fourD h ρ' ε) < ⊤ :=
    (measure_mono (sdiff_subset.trans (C_sub_hbox hg hm))).trans_lt (volume_hbox_lt_top 4 h₀)
  have hn := norm_setIntegral_le_of_norm_le_const hfin (f := G4int F g) (C := 2 / h₀ ^ (4 + 1))
    fun t ht => abs_G4int_le hF hg hh₀ hm ht.1
  rw [Real.norm_eq_abs] at hn
  have hM : 0 ≤ 2 / h₀ ^ (4 + 1) := by positivity
  have h2 := (le_abs_self _).trans (hn.trans (mul_le_mul_of_nonneg_left hv hM))
  rw [G4Gain_eq, ← e]
  linarith

/-- `fourMarkDensity_limit`, given the wall continuity statement `WallsHyp`. -/
theorem fourMarkDensity_limit_of_walls (hW : WallsHyp) {F f : ℝ → ℝ} (hF : SieveProfiles F f)
    {g : FourthMark} (hg : g.Valid) (hb : g.Boxed) {c : ℝ} (hc : UStar F f - G4Gain F g < c) :
    ∃ h ρ' ε : ℝ, Params h ρ' ε ∧ fourMarkDensity F f g h ρ' ε ≤ c := by
  have hf := hF.eq_vf; subst hf
  set η := c - (UStar F vf - G4Gain F g) with hη
  have hη0 : 0 < η := by linarith
  have hρ : (0:ℝ) < ρU := by norm_num [ρU]
  have hρv : ρU = 19 / 96 := rfl
  have hμv : μU = 25 / 128 := rfl
  obtain ⟨h₀, hh₀, _, _, hm'⟩ := boxed_margin hb
  have hm : ∀ t ∈ g.C, h₀ ≤ t 3 := fun t ht => (hm' t ht).1
  have hUM : 0 < UM := div_pos (by positivity) (pow_pos hρ 4)
  set K := 576 * Real.exp 2 / ρU ^ 4 with hKdef
  have hK : 0 < K := div_pos (by positivity) (pow_pos hρ 4)
  obtain ⟨δc, hδc, hcont⟩ := Metric.continuousAt_iff.1 continuousAt_ref (η / 16) (by positivity)
  set m := min (δc / 2) (min (η / (32 * UM)) (1 / 1000)) with hmdef
  have hm0 : 0 < m := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hm1 : m ≤ δc / 2 := min_le_left _ _
  have hm2 : m ≤ η / (32 * UM) := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ 1 / 1000 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ' := ρU - m with hρ'
  set h := min (1 / 1000) (min h₀ (η / (32 * (K + UM)))) with hhdef
  have hh : 0 < h := lt_min (by norm_num) (lt_min hh₀ (by positivity))
  have hh1 : h ≤ 1 / 1000 := min_le_left _ _
  have hh2 : h ≤ h₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hh3 : h ≤ η / (32 * (K + UM)) := (min_le_right _ _).trans (min_le_right _ _)
  have hM4 : 0 < 2 / h₀ ^ (4 + 1) := by positivity
  obtain ⟨ε, hε, hε1, hv⟩ := volume_C_diff_fourD hW hg hm (h := h) (ρ' := ρ') hh2
    (by rw [hρ', hρv, hμv]; linarith) (δ := η / (16 * (2 / h₀ ^ (4 + 1)))) (by positivity)
  have hρ0 : 1 / 10 ≤ ρ' := by rw [hρ', hρv]; linarith
  have hρ1 : ρ' < ρU := by rw [hρ']; linarith
  refine ⟨h, ρ', ε, ⟨hh, hh1, hε, hε1, hρ0, hρ1⟩, ?_⟩
  rw [fourMarkDensity_decomp hF hg hb hh hh1 hρ0 hρ1 hε]
  -- the small terms
  have hS : |smallErr h ρ'| ≤ 12 * (expErr h / h ^ 3) := small_terms_le hh hh1 hρ1
  have hE := expErr_div_le hh
  have hKh : K * h ≤ η / 32 := by
    have : (K + UM) * h ≤ η / 32 := by
      calc (K + UM) * h ≤ (K + UM) * (η / (32 * (K + UM))) := by gcongr
        _ = η / 32 := by field_simp
    nlinarith
  have hS' : smallErr h ρ' ≤ η / 32 := by
    have : 12 * (expErr h / h ^ 3) ≤ K * h := by
      rw [hKdef]
      calc 12 * (expErr h / h ^ 3) ≤ 12 * (48 * Real.exp 2 / ρU ^ 4 * h) := by gcongr
        _ = _ := by ring
    linarith [le_abs_self (smallErr h ρ')]
  -- the reference term
  have hc1 : |Ft (ΘU / ρ') / ρ' - Ft (ΘU / ρU) / ρU| < η / 16 := by
    have e : ρU - m - ρU = -m := by ring
    have hd : dist ρ' ρU < δc := by
      rw [Real.dist_eq, hρ', e, abs_neg, abs_of_pos hm0]; linarith
    have := hcont hd
    rwa [Real.dist_eq] at this
  -- the (U) integrals
  have hU := abs_int_Uint_diff hh hρ1.le
  have hUh : UM * h ≤ η / 32 := by
    have : (K + UM) * h ≤ η / 32 := by
      calc (K + UM) * h ≤ (K + UM) * (η / (32 * (K + UM))) := by gcongr
        _ = η / 32 := by field_simp
    nlinarith
  have hUm : UM * m ≤ η / 32 := by
    calc UM * m ≤ UM * (η / (32 * UM)) := by gcongr
      _ = η / 32 := by field_simp
  have hU' : UM * (h + (ρU - ρ')) ≤ η / 16 := by
    rw [hρ', show ρU - (ρU - m) = m by ring]; linarith
  -- the gain
  have hG := G4Gain_le hF hg hb hh₀ hm hv
  have hG' : 4 * (2 / h₀ ^ (4 + 1) * (η / (16 * (2 / h₀ ^ (4 + 1))))) = η / 4 := by
    field_simp; ring
  rw [hG'] at hG
  have hUS : UStar F vf = 4 * (Ft (ΘU / ρU) / ρU) + 4 * ∫ t in threeMarkDomain, Uint t := by
    rw [UStar_eq, eqOn_Ft hF (by rw [le_div_iff₀ hρ]; norm_num [ρU, ΘU])]; ring
  have hcη : c = η + (UStar F vf - G4Gain F g) := by rw [hη]; ring
  rw [hcη, hUS]
  have a1 := (abs_lt.1 hc1).2
  have a2 := (abs_le.1 (hU.trans hU')).1
  linarith

end Goldbach1745928.V7.Upper
