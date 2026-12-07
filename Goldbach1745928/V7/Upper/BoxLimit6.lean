import Goldbach1745928.V7.Upper.BoxLimit5

/-!
# V7 §4, limit of the four-mark density: the four-mark term minus the gain
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer Sieve

/-- The four-mark integrand at the default cap. -/
noncomputable def Phi3 : (Fin 4 → ℝ) → ℝ := mdI Ft (fun t => t 3) (fun t => T3v (init3 t))

theorem measurable_Phi3 : Measurable Phi3 :=
  measurable_mdI continuous_Ft (measurable_pi_apply 3) (measurable_T3v.comp measurable_init)

section
variable {F f : ℝ → ℝ} (hF : SieveProfiles F f) {g : FourthMark} (hg : g.Valid) {h₀ : ℝ}
  (hm : ∀ t ∈ g.C, h₀ ≤ t 3)
include hF hg hm

theorem Phi4_eq_on_C {t : Fin 4 → ℝ} (ht : t ∈ g.C) :
    mdI F (fun t => t 3) (T4v g) t = mdI Ft (fun t => t 3) (fun _ => g.T4 t) t := by
  obtain ⟨a, b, c, d, e, h1, h2⟩ := C_facts hg hm ht
  have h3 : 0 < t 3 := lt_of_lt_of_le (hg.ordered t ht).1 le_rfl
  have harg : 1 ≤ (g.T4 t - ∑ i, t i) / t 3 := by
    rw [Fin.sum_univ_four]
    exact (h1.trans (div_lt_div_of_pos_right (by linarith) h3)).le
  simp only [mdI, T4v, if_pos ht]
  rw [eqOn_Ft hF harg]

theorem G4int_eq_on_C {t : Fin 4 → ℝ} (ht : t ∈ g.C) :
    G4int F g t = Phi3 t - mdI Ft (fun t => t 3) (fun _ => g.T4 t) t := by
  obtain ⟨a, b, c, d, e, h1, h2⟩ := C_facts hg hm ht
  have h3 : 0 < t 3 := (hg.ordered t ht).1
  have harg2 : 1 ≤ (g.T4 t - (t 0 + t 1 + t 2 + t 3)) / t 3 :=
    (h1.trans (div_lt_div_of_pos_right (by linarith) h3)).le
  have hd : t 3 * (t 0 * t 1 * t 2 * t 3) = t 0 * t 1 * t 2 * t 3 ^ 2 := by ring
  simp only [G4int, Phi3, mdI, Fin.sum_univ_four, Fin.prod_univ_four, hd]
  rw [sub_div, eqOn_Ft hF h1.le, eqOn_Ft hF harg2]
  rfl

omit hF in
theorem abs_Phi4_on_C (hh₀ : 0 < h₀) {t : Fin 4 → ℝ} (ht : t ∈ g.C) :
    |mdI Ft (fun t => t 3) (fun _ => g.T4 t) t| ≤ 1 / h₀ ^ (4 + 1) :=
  abs_mdI_le abs_Ft_le hh₀ (C_sub_hbox hg hm ht) (hm t ht)

omit hF in
theorem abs_Phi3_on_C (hh₀ : 0 < h₀) {t : Fin 4 → ℝ} (ht : t ∈ g.C) :
    |Phi3 t| ≤ 1 / h₀ ^ (4 + 1) :=
  abs_mdI_le abs_Ft_le hh₀ (C_sub_hbox hg hm ht) (hm t ht)

theorem integrableOn_G4int (hb : g.Boxed) (hh₀ : 0 < h₀) {S : Set (Fin 4 → ℝ)}
    (hS : MeasurableSet S) : IntegrableOn (G4int F g) (S ∩ g.C) := by
  refine integrableOn_cells hb (C_sub_hbox hg hm) hS (M := 2 / h₀ ^ (4 + 1))
    (fun I => ⟨fun t => Phi3 t - mdI Ft (fun t => t 3) (fun s => vCap (∑ i ∈ I, s i)) t,
      measurable_Phi3.sub (measurable_mdI continuous_Ft (measurable_pi_apply 3)
        ((continuous_vCap.comp (continuous_finsetSum I fun i _ => continuous_apply i)).measurable)),
      fun t ht hc => by rw [G4int_eq_on_C hF hg hm ht, hc]; rfl⟩) fun t ht => ?_
  rw [G4int_eq_on_C hF hg hm ht]
  have := abs_Phi3_on_C hg hm hh₀ ht
  have := abs_Phi4_on_C hg hm hh₀ ht
  calc _ ≤ |Phi3 t| + |mdI Ft (fun t => t 3) (fun _ => g.T4 t) t| := abs_sub _ _
    _ ≤ _ := by rw [show 2 / h₀ ^ (4 + 1) = 1 / h₀ ^ (4 + 1) + 1 / h₀ ^ (4 + 1) by ring]; linarith

theorem G4int_nonneg {t : Fin 4 → ℝ} (ht : t ∈ g.C) : 0 ≤ G4int F g t := by
  obtain ⟨a, b, c, d, e, h1, h2⟩ := C_facts hg hm ht
  have h3 : 0 < t 3 := (hg.ordered t ht).1
  have harg2 : (T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2 + t 3)) / t 3 ≤
      (g.T4 t - (t 0 + t 1 + t 2 + t 3)) / t 3 :=
    (div_lt_div_of_pos_right (by linarith) h3).le
  unfold G4int
  rw [eqOn_Ft hF h1.le, eqOn_Ft hF (h1.le.trans harg2)]
  apply div_nonneg (by linarith [Ft_anti harg2])
  have : 0 < t 2 := by linarith
  have : 0 < t 1 := by linarith
  have : 0 < t 0 := by linarith
  positivity

end

theorem fourD_facts {h ρ' ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) {t : Fin 4 → ℝ} (ht : t ∈ fourD h ρ' ε) :
    1 < (T3v (init3 t) - ∑ i, t i) / t 3 := by
  obtain ⟨⟨⟨a1, a2, a3, a4⟩, hE⟩, b1, b2⟩ := ht
  have hE' := expandSet_le hE
  change t 0 + t 1 + 3 * t 2 + ε ≤ T3v (init3 t) at hE'
  change h ≤ t 2 at a1
  have hl : ∀ i : Fin 3, init3 t i = t i.castSucc := fun _ => rfl
  rw [Fin.sum_univ_four, lt_div_iff₀ (by linarith)]
  linarith

/-- The four-mark term with the improved cap = default four-mark term minus the gain on
`fourD ∩ C₄`. -/
theorem four_split {F f : ℝ → ℝ} (hF : SieveProfiles F f) {g : FourthMark} (hg : g.Valid)
    (hb : g.Boxed) {h₀ : ℝ} (hh₀ : 0 < h₀) (hm : ∀ t ∈ g.C, h₀ ≤ t 3) {h ρ' ε : ℝ} (hh : 0 < h)
    (hρ1 : ρ' ≤ 1) (hε : 0 < ε) :
    markedDensity F (fourD h ρ' ε) (fun t => t 3) (T4v g) =
      markedDensity Ft (fourD h ρ' ε) (fun t => t 3) (fun t => T3v (init3 t)) -
        4 * ∫ t in fourD h ρ' ε ∩ g.C, G4int F g t := by
  set D4 := fourD h ρ' ε
  have hD := measurableSet_fourD (h := h) (ρ' := ρ') ε
  have hCm := hg.measurable
  have hΦ3 : IntegrableOn Phi3 D4 :=
    integrableOn_mdI continuous_Ft abs_Ft_le (measurable_pi_apply 3)
      (measurable_T3v.comp measurable_init) hh hD (fourD_sub hρ1 ε) fun t ht => ht.2.1
  have hoff : EqOn Phi3 (mdI F (fun t => t 3) (T4v g)) (D4 \ g.C) := fun t ht => by
    have h1 := fourD_facts hh hε.le ht.1
    simp only [Phi3, mdI, T4v, if_neg ht.2]
    rw [eqOn_Ft hF h1.le]
  have hΦ4C : IntegrableOn (mdI F (fun t => t 3) (T4v g)) (D4 ∩ g.C) :=
    integrableOn_cells hb (C_sub_hbox hg hm) hD (M := 1 / h₀ ^ (4 + 1))
      (fun I => ⟨mdI Ft (fun t => t 3) (fun s => vCap (∑ i ∈ I, s i)),
        measurable_mdI continuous_Ft (measurable_pi_apply 3)
          ((continuous_vCap.comp (continuous_finsetSum I fun i _ => continuous_apply i)).measurable),
        fun t ht hc => by rw [Phi4_eq_on_C hF hg hm ht, hc]; rfl⟩)
      fun t ht => by rw [Phi4_eq_on_C hF hg hm ht]; exact abs_Phi4_on_C hg hm hh₀ ht
  have hΦ4 : IntegrableOn (mdI F (fun t => t 3) (T4v g)) D4 := by
    rw [← inter_union_sdiff D4 g.C]
    exact hΦ4C.union ((hΦ3.mono_set sdiff_subset).congr_fun hoff (hD.diff hCm))
  have e4 := integral_inter_add_sdiff hCm hΦ4
  have e3 := integral_inter_add_sdiff hCm hΦ3
  have ed := setIntegral_congr_fun (μ := volume) (hD.diff hCm) hoff
  have eG : ∫ t in D4 ∩ g.C, G4int F g t =
      (∫ t in D4 ∩ g.C, Phi3 t) - ∫ t in D4 ∩ g.C, mdI F (fun t => t 3) (T4v g) t := by
    refine (setIntegral_congr_fun (hD.inter hCm) fun t ht => ?_).trans
      (integral_sub (hΦ3.mono_set inter_subset_left) hΦ4C)
    rw [G4int_eq_on_C hF hg hm ht.2, Phi4_eq_on_C hF hg hm ht.2]
  rw [markedDensity_eq, markedDensity_eq]
  change 4 * ∫ t in D4, mdI F (fun t => t 3) (T4v g) t = 4 * (∫ t in D4, Phi3 t) - _
  linarith

end Goldbach1745928.V7.Upper
