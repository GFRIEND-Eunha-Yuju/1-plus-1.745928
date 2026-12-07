import Goldbach1745928.V7.Transfer.UpperChoice

/-!
# Lower certificate, final wiring

`LowerProof.lean` cannot import `UpperChoice.lean` (the upper chain imports `LowerProof`), so
the final Buchstab-step assembly of the lower certificate lives here, using the proved upper
certificate.
-/

open MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

namespace Goldbach1745928.V7.Transfer

/-- **`exists_lowerCertified`** (V7 §3, lower half): one Buchstab step
(LowerProof.lean ingredients), with the upper certificate of the derived term from
`exists_upperCertified_proved`. -/
theorem exists_lowerCertified_final {F f : ℝ → ℝ} (hFf : SieveProfiles F f)
    {h : ℝ} {k r : ℕ} {m : MarkedTerm r} (hreg : m.Regular h) (hlow : m.LowerHyp k)
    {η : ℝ} (hη : 0 < η) (δmax : ℝ) (hδmax : 0 < δmax) :
    ∃ δ > 0, δ ≤ δmax ∧ ∃ ε₀ > 0, ∃ M : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ S : LowerSieveData N m f η, Certificate δ ε₀ M k N S.Q S.ρ := by
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨K, c, P⟩ := exists_goodLowerPiece hFf hreg hlow hη3
  obtain ⟨ξ, hξ, hξh, δ₀, hδ₀, hfl⟩ := exists_flCertified hFf hreg P hη3
  have hR := derived_regular hreg P hξ hξh
  have hU := derived_upperHyp hreg P hξ hξh
  obtain ⟨δ, hδ, hδle, ε₂, hε₂, M₂, N₂, hup⟩ :=
    exists_upperCertified_proved hFf hR hU hη3 (min δmax δ₀) (lt_min hδmax hδ₀)
  obtain ⟨ε₁, hε₁, M₁, N₁, hlo⟩ := hfl δ hδ (hδle.trans (min_le_right _ _))
  have LPD : LowerPieceData K m.z m.T h ξ :=
    { compact := P.compact
      h_pos := hreg.h_pos
      xi_pos := hξ
      marks_ge := fun t ht i => ((hreg.mem t (P.sub ht)).2 i).1
      xi_le := fun t ht => hξh.trans (hreg.cutoff t (P.sub ht)).1
      sep := fun t ht => by
        have h1 := P.sep t ht
        have h2 := (hreg.cutoff t (P.sub ht)).1
        have := hreg.h_pos
        nlinarith [P.c_pos]
      z_cont := P.z_cont
      T_cont := P.T_cont }
  refine ⟨δ, hδ, hδle.trans (min_le_left _ _), max ε₁ ε₂, lt_max_of_lt_left hε₁, M₁ + M₂,
    max (max N₁ N₂) 2, fun N hN hev => ?_⟩
  have hN1 : N ≥ N₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N ≥ N₂ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 1 < N := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hN)
  obtain ⟨S₁, C₁⟩ := hlo N hN1 hev
  obtain ⟨S₂, C₂⟩ := hup N hN2 hev
  let mK : MarkedTerm r := ⟨K, m.z, m.T, m.W⟩
  have hpt : ∀ n, 1 ≤ n → n ≤ N → markCount N mK.D mK.z n =
      markCount N (flTerm K ξ m.T).D (flTerm K ξ m.T).z n -
        markCount N (derivedTerm K m.z ξ m.T).D (derivedTerm K m.z ξ m.T).z n := by
    intro n _ _
    have := markCount_buchstab (N := N) hN3 (K := K) (z := m.z) (ξ := ξ)
      (fun t ht => (hreg.cutoff t (P.sub ht)).2) LPD.xi_le n
    simp only [flTerm, derivedTerm, mK]
    linarith
  have hden := markedDensity_buchstab hFf LPD
  let S := lowerData_combine (m := mK) S₁ S₂ C₁.supp C₂.supp hpt hden le_rfl
    (singularFactor_div_log_nonneg N)
  exact ⟨lowerData_enlarge S P.sub rfl P.dens (by linarith), C₁.sub C₂⟩

end Goldbach1745928.V7.Transfer
