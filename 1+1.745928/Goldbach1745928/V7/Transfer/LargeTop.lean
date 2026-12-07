import Goldbach1745928.V7.Transfer.LargeCore
import Goldbach1745928.V7.Lichtman.Prop52Statement

/-!
# V7 §3.7–§3.9: reduction of a large-slot box to rough `Λ`-slots

(`LargeBox`, `LargeBasic`, `LargeExc`, `LargePP` give the elementary reductions.)
* `lamCore`: the rough-`Λ` core estimate (Heath-Brown, medium / no medium slot).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- **The rough-`Λ` core, rank one** (V7 `lem:rectangularization`, `lem:rough-sw`, Prop 5.2,
`lem:completed-intervals`, `lem:no-medium-slot`): a slot `[lo, t)` above `N^{1/3+δ/8}`
inside `[lo, 2lo+1]`, with `lo ≥ N/(log N)^B` and `t - 1 < N`. -/
theorem lamCore1 (h52 : Lichtman.LichtmanProp52) {B δ ε₀ M A : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ lo t : ℕ,
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo → lo ≤ t → t ≤ 2 * lo + 1 →
        (N : ℝ) / Real.log N ^ B ≤ lo → t - 1 < N →
        |wErr N Q (P.coeff N) (lamAF (Lichtman.z0 N) lo t)| ≤ (N : ℝ) / Real.log N ^ A := by
  exact lamCore1_proved h52 hB hδ hδ1 hε₀

/-- **The rough-`Λ` core, rank two.** -/
theorem lamCore2 (h52 : Lichtman.LichtmanProp52) {B δ ε₀ M A : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ lo₁ t₁ lo₂ t₂ : ℕ,
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo₁ → lo₁ ≤ t₁ → t₁ ≤ 2 * lo₁ + 1 →
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo₂ → lo₂ ≤ t₂ → t₂ ≤ 2 * lo₂ + 1 →
        (N : ℝ) / Real.log N ^ B ≤ (lo₁ : ℝ) * lo₂ → (t₁ - 1) * (t₂ - 1) < N →
        |wErr N Q (P.coeff N) (lamAF (Lichtman.z0 N) lo₁ t₁ * lamAF (Lichtman.z0 N) lo₂ t₂)| ≤
          (N : ℝ) / Real.log N ^ A := by
  exact lamCore2_proved h52 hB hδ hδ1 hε₀

end Goldbach1745928.V7.Transfer
