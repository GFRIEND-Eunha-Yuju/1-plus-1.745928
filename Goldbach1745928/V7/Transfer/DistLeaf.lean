import Goldbach1745928.V7.Transfer.DistSmall
import Goldbach1745928.V7.Transfer.DistLarge

/-! # Per-box leaf: case split small slot / no small slot -/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem trueDisc_piece_le (h52 : Lichtman.LichtmanProp52) {κ B δ ε₀ M A : ℝ} {k : ℕ}
    (hκ : 0 < κ) (hB : 0 < B) (hδ : 0 < δ) (hδmax : δ ≤ deltaMax κ) (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ b : Box k, b.Admissible κ B N →
        |trueDisc N Q b (P.coeff N)| ≤ (N : ℝ) / Real.log N ^ A := by
  obtain ⟨N₁, h₁⟩ := trueDisc_smallSlot (M := M) (A := A) (k := k) h52 hκ hB hδ hδmax hε₀
  obtain ⟨N₂, h₂⟩ := trueDisc_largeSlots (M := M) (A := A) (k := k) h52 hκ hB hδ hδmax hε₀
  refine ⟨max N₁ N₂, fun N hN hev Q P hQ hl hc hP b hb => ?_⟩
  by_cases hs : ∃ i, (b.hi i : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 3 + δ / 8) + 1
  · exact h₁ N (le_of_max_le_left hN) hev Q P hQ hl hc hP b hb hs
  · push Not at hs
    exact h₂ N (le_of_max_le_right hN) hev Q P hQ hl hc hP b hb hs

end Goldbach1745928.V7.Transfer
