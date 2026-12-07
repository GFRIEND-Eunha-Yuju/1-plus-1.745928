import Goldbach1745928.V7.Upper.BoxLimit9

/-!
# V7 §4, limit of the four-mark density: the exact decomposition at fixed `h, ρ', ε`
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer Sieve

/-- The small-cutoff comparison terms. -/
noncomputable def smallErr (h ρ' : ℝ) : ℝ :=
  (markedDensity Ft (univ : Set (Fin 0 → ℝ)) (fun _ => h) (fun _ => 49 / 100) -
      markedDensity Ft (univ : Set (Fin 0 → ℝ)) (fun _ => h) (fun _ => ΘU)) -
    (markedDensity vf (oneD h ρ') (fun _ => h) (fun t => vCap (t 0)) -
      markedDensity vf (oneD h ρ') (fun _ => h) (fun _ => ΘU)) +
    (markedDensity Ft (twoD h ρ') (fun _ => h) (fun t => vCap (t 0)) -
      markedDensity Ft (twoD h ρ') (fun _ => h) (fun _ => ΘU))

/-- `fourMarkDensity = small terms + reference + (U) on threeD - gain on fourD ∩ C₄`. -/
theorem fourMarkDensity_decomp {F : ℝ → ℝ} (hF : SieveProfiles F vf) {g : FourthMark}
    (hg : g.Valid) (hb : g.Boxed) {h ρ' ε : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 1000)
    (hρ0 : 1 / 10 ≤ ρ') (hρ : ρ' < ρU) (hε : 0 < ε) :
    fourMarkDensity F vf g h ρ' ε = smallErr h ρ' + 4 * (Ft (ΘU / ρ') / ρ') +
      4 * (∫ t in threeD h ρ', Uint t) - 4 * ∫ t in fourD h ρ' ε ∩ g.C, G4int F g t := by
  have hρv : ρU = 19 / 96 := rfl
  have hρ1 : ρ' ≤ 1 := by linarith
  obtain ⟨h₀, hh₀, _, _, hm⟩ := boxed_margin hb
  have e0 : markedDensity F (univ : Set (Fin 0 → ℝ)) (fun _ => h) (fun _ => 49 / 100) =
      markedDensity Ft (univ : Set (Fin 0 → ℝ)) (fun _ => h) (fun _ => 49 / 100) := by
    rw [markedDensity_fin0, markedDensity_fin0, eqOn_Ft hF]
    rw [le_div_iff₀ hh]; linarith
  have e2 : markedDensity F (twoD h ρ') (fun _ => h) (fun t => vCap (t 0)) =
      markedDensity Ft (twoD h ρ') (fun _ => h) (fun t => vCap (t 0)) := by
    refine markedDensity_congr bl_measurableSet_twoD fun t ht => eqOn_Ft hF ?_
    obtain ⟨a, b, c⟩ := ht
    have := rho_add_two_le_vCap (t := t 0) (by linarith) (by linarith)
    rw [Fin.sum_univ_two, le_div_iff₀ hh]; linarith
  have e4 := four_split hF hg hb hh₀ (fun t ht => (hm t ht).1) hh hρ1 hε
  have ec := collapse_identity (ρ' := ρ') hh hρ1 hε
  have eu : markedDensity vf (threeD h ρ' ∩ expandSet ε) (fun t => t 2) T3v +
      markedDensity vf (threeD h ρ' \ expandSet ε) (fun t => t 2) T3v =
      markedDensity vf (threeD h ρ') (fun t => t 2) T3v := by
    simp only [markedDensity_eq]
    rw [← mul_add, integral_inter_add_sdiff (measurableSet_expandSet ε)
      (integrableOn_mdI continuous_vf abs_vf_le (measurable_pi_apply 2) measurable_T3v hh
        measurableSet_threeD (threeD_sub hρ1) fun t ht => ht.1)]
  have er := reference_identity hh (by linarith) hρ
  have e3 := md_three_sub (ρ' := ρ') hh hρ1
  unfold fourMarkDensity smallErr
  rw [e0, e2, e4]
  linarith

end Goldbach1745928.V7.Upper
