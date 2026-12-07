import Goldbach1745928.V7.Transfer.DistPiece
import Goldbach1745928.V7.Transfer.LowerFinal

/-!
# V7 §3.6–§3.9: distribution of certified coefficients (level-3 split)

`distributionOK_of_certificate` is reduced, by linearity of the box discrepancy in
the coefficient, to
* `distOK_bv` — the below-half part on rank-one boxes (Bombieri–Vinogradov);
* `distOK_piece` — one Prop-5.2-legal piece (V7 §3.6–§3.9).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- **Below-half part** (Bombieri–Vinogradov on the original prime sequence). -/
theorem distOK_bv {κ B C η δ M : ℝ} (hκ : 0 < κ) (hB : 0 < B) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (ρ : ℕ → ℝ), (∀ d, |ρ d| ≤ M) →
      (∀ d, ρ d ≠ 0 → 1 ≤ d ∧ d ≤ Q ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 2 - δ) ∧ d.Coprime N) →
      ∀ bs : List (Box 1), (bs.length : ℝ) ≤ Real.log N ^ C →
        (∀ b ∈ bs, b.Admissible κ B N) →
        (bs.map fun b => |disc N Q b ρ|).sum ≤ η * H N :=
  distOK_bv' hκ hB hη hδ

/-- **One legal piece** (V7 §3.6–§3.9, from Lichtman Prop 5.2). -/
theorem distOK_piece (h52 : Lichtman.LichtmanProp52) {κ B C η δ ε₀ M : ℝ} {k : ℕ}
    (hκ : 0 < κ) (hB : 0 < B) (hη : 0 < η) (hδ : 0 < δ) (hδmax : δ ≤ deltaMax κ)
    (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q →
      ∀ bs : List (Box k), (bs.length : ℝ) ≤ Real.log N ^ C →
        (∀ b ∈ bs, b.Admissible κ B N) →
        (bs.map fun b => |disc N Q b (P.coeff N)|).sum ≤ η * H N :=
  distOK_piece_proved h52 hκ hB hη hδ hδmax hε₀

theorem distributionOK_of_certificate (h52 : Lichtman.LichtmanProp52)
    {κ B C η δ ε₀ M : ℝ} {k : ℕ} (hκ : 0 < κ) (hB : 0 < B) (hη : 0 < η)
    (hδ : 0 < δ) (hδmax : δ ≤ deltaMax κ) (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (ρ : ℕ → ℝ),
      Certificate δ ε₀ M k N Q ρ → DistributionOK κ B C η k N Q ρ := by
  have hM1 : 0 < |M| + 1 := by positivity
  set η' := η / (|M| + 1) with hη'
  have hη'pos : 0 < η' := div_pos hη hM1
  obtain ⟨N₁, hN₁⟩ := distOK_bv (C := C) (M := M) hκ hB hη'pos hδ
  obtain ⟨N₂, hN₂⟩ := distOK_piece (C := C) (M := M) (k := k) h52 hκ hB hη'pos hδ hδmax hε₀
  refine ⟨max 2 (max N₁ N₂), fun N hN hev Q ρ hcert bs hlen hadm => ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_left hN
  have hNa : N₁ ≤ N := le_of_max_le_left (le_of_max_le_right hN)
  have hNb : N₂ ≤ N := le_of_max_le_right (le_of_max_le_right hN)
  have hH := (H_pos hN2).le
  obtain ⟨hlev, ⟨ρbv, ps, hsplit, hbvb, hbvs, hlenps, hps⟩, _⟩ := hcert
  -- below-half part
  have hbv : (bs.map fun b => |disc N Q b ρbv|).sum ≤ η' * H N := by
    by_cases hk : k = 1
    · subst hk
      exact hN₁ N hNa hev Q ρbv hbvb (fun d hd => by
        obtain ⟨_, h1, h2, h3, h4⟩ := hbvs d hd; exact ⟨h1, h2, h3, h4⟩) bs hlen hadm
    · have h0 : ∀ d, ρbv d = 0 := fun d => by
        by_contra hd; exact hk (hbvs d hd).1
      have : ∀ b ∈ bs, |disc N Q b ρbv| = 0 := fun b _ => by
        rw [disc_congr N Q b h0, disc_zero, abs_zero]
      rw [List.map_congr_left this]
      simp only [List.map_const', List.sum_replicate, smul_zero]
      positivity
  -- pieces
  have hpc : ∀ P ∈ ps, (bs.map fun b => |disc N Q b (P.coeff N)|).sum ≤ η' * H N :=
    fun P hP => by
      obtain ⟨h1, h2, h3⟩ := hps P hP
      exact hN₂ N hNb hev Q P hlev h1 h2 h3 bs hlen hadm
  have hpieces : (ps.map fun P => (bs.map fun b => |disc N Q b (P.coeff N)|).sum).sum ≤
      ps.length * (η' * H N) := list_sum_le_card_mul ps _ hpc
  -- pointwise triangle inequality
  have hpt : ∀ b ∈ bs, |boxSieveSum N b ρ - b.card * meanDensity Q ρ| ≤
      |disc N Q b ρbv| + (ps.map fun P => |disc N Q b (P.coeff N)|).sum := fun b _ => by
    have e : disc N Q b ρ = disc N Q b ρbv + (ps.map fun P => disc N Q b (P.coeff N)).sum := by
      rw [disc_congr N Q b hsplit, disc_add, disc_listSum]
    show |disc N Q b ρ| ≤ _
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (list_abs_sum_le _ _))
  have hsum := list_sum_le_sum bs _ _ hpt
  rw [list_sum_map_add, list_sum_comm] at hsum
  have hlenM : (ps.length : ℝ) ≤ |M| := hlenps.trans (le_abs_self M)
  have hfin : η' * H N + ps.length * (η' * H N) ≤ η * H N := by
    have : η' * H N + ps.length * (η' * H N) = (1 + ps.length) * η' * H N := by ring
    rw [this]
    have h1 : (1 + ps.length) * η' ≤ η := by
      rw [hη', ← mul_div_assoc, div_le_iff₀ hM1]; nlinarith
    exact mul_le_mul_of_nonneg_right h1 hH
  linarith

theorem upperInputs_of_prop52 (h52 : Lichtman.LichtmanProp52) {F f : ℝ → ℝ}
    (hFf : SieveProfiles F f) : UpperInputs F := by
  intro κ B h k r m hκ hB hreg hup C η hη
  obtain ⟨δ, hδ, hδm, ε₀, hε₀, M, N₁, hN₁⟩ :=
    exists_upperCertified_proved hFf hreg hup hη (deltaMax κ) (deltaMax_pos hκ)
  obtain ⟨N₂, hN₂⟩ := distributionOK_of_certificate (C := C) (M := M) (k := k) h52 hκ hB hη
    hδ hδm hε₀
  refine ⟨max N₁ N₂, fun N hN hev => ?_⟩
  obtain ⟨S, hS⟩ := hN₁ N (le_of_max_le_left hN) hev
  exact ⟨S, hN₂ N (le_of_max_le_right hN) hev S.Q S.ρ hS⟩

theorem lowerInputs_of_prop52 (h52 : Lichtman.LichtmanProp52) {F f : ℝ → ℝ}
    (hFf : SieveProfiles F f) : LowerInputs f := by
  intro κ B h k r m hκ hB hreg hlow C η hη
  obtain ⟨δ, hδ, hδm, ε₀, hε₀, M, N₁, hN₁⟩ :=
    exists_lowerCertified_final hFf hreg hlow hη (deltaMax κ) (deltaMax_pos hκ)
  obtain ⟨N₂, hN₂⟩ := distributionOK_of_certificate (C := C) (M := M) (k := k) h52 hκ hB hη
    hδ hδm hε₀
  refine ⟨max N₁ N₂, fun N hN hev => ?_⟩
  obtain ⟨S, hS⟩ := hN₁ N (le_of_max_le_left hN) hev
  exact ⟨S, hN₂ N (le_of_max_le_right hN) hev S.Q S.ρ hS⟩

end Goldbach1745928.V7.Transfer
