import Goldbach1745928.V7.Transfer.LargeCoreDefs
import Goldbach1745928.V7.Transfer.LargeMT9
import Goldbach1745928.V7.Transfer.LargeML
import Goldbach1745928.V7.Transfer.LargeHB
import Goldbach1745928.V7.Transfer.LargeNM1
import Goldbach1745928.V7.Transfer.LargeNM2

/-!
# V7 §3.7–§3.9: statements of the core lemmas

* `wErr_lam_expand`: Heath-Brown identity of order three on a slot, split into dyadic factors.
* `medium_cell`: Lichtman Prop 5.2 for `α * β`, `α` one rough medium factor restricted to an
  interval (a cell), `β` 1-bounded (V7 §3.8 after `lem:rough-sw`).
* `medium_term`: a term with a medium factor (cells for the coupling, truncation of `β`).
* `noMedium1`, `noMedium2`: terms without a medium factor (V7 `lem:no-medium-slot`,
  `lem:completed-intervals`).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- **Heath-Brown expansion of a rough `Λ`-slot** into dyadic factor products. -/
theorem wErr_lam_expand {N Q : ℕ} (c : ℕ → ℝ) (z : ℝ) {lo t K : ℕ} (hlo : 1 ≤ lo)
    (ht : t ≤ 2 * lo + 1) (hK : N ≤ 2 ^ K) (g : ArithmeticFunction ℝ) :
    wErr N Q c (lamAF z lo t * g) =
      ∑ j ∈ Icc 1 3, hbCoef j *
        ∑ r ∈ Fintype.piFinset (fun _ : Fin (hbKinds j).length => range (K + 1)),
          wErr N Q c (cutAF lo t (prodFac z (hbY lo) (hbList j r)) * g) := by
  exact wErr_lam_expand_proved c z hlo ht hK g

/-- **Prop 5.2 for one medium cell.** -/
theorem medium_cell (h52 : Lichtman.LichtmanProp52) {B δ ε₀ M A : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ (f : SlotKind × ℕ) (Y lo hi : ℕ), IsMed N δ f →
      ∀ β : ArithmeticFunction ℝ, (∀ m, |β m| ≤ 1) →
      (∀ a m, cutAF lo hi (facAF (Lichtman.z0 N) Y f) a ≠ 0 → β m ≠ 0 →
        (N : ℝ) / Real.log N ^ B ≤ (a * m : ℕ) ∧ a * m < N) →
      |wErr N Q (P.coeff N) (cutAF lo hi (facAF (Lichtman.z0 N) Y f) * β)| ≤
        (N : ℝ) / Real.log N ^ A := by
  exact medium_cell_proved h52 hB hδ hδ1 hε₀

/-- **A term with a medium factor.** `G` is the other slot (or `1`). -/
theorem medium_term (h52 : Lichtman.LichtmanProp52) {B δ ε₀ M A : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ (f : SlotKind × ℕ) (l : List (SlotKind × ℕ)) (Y lo t lo₂ t₂ : ℕ)
      (G : ArithmeticFunction ℝ), IsMed N δ f → l.length ≤ 5 →
      (∀ m, |G m| ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ)) →
      (∀ m, G m ≠ 0 → lo₂ ≤ m ∧ m < t₂) →
      (N : ℝ) ^ (1 / 3 + δ / 8) < lo → lo ≤ t → t ≤ 2 * lo + 1 → 1 ≤ lo₂ →
      (N : ℝ) / Real.log N ^ B ≤ (lo : ℝ) * lo₂ → (t - 1) * (t₂ - 1) < N →
      |wErr N Q (P.coeff N)
          (cutAF lo t (facAF (Lichtman.z0 N) Y f * prodFac (Lichtman.z0 N) Y l) * G)| ≤
        (N : ℝ) / Real.log N ^ A :=
  medium_term_of_cell hδ fun _ => medium_cell h52 hB hδ hδ1 hε₀

/-- **No medium factor, rank one** (one or two long smooth factors). -/
theorem noMedium1 {B δ Cc A : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : ℕ) (c : ℕ → ℝ), (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
      (∀ d, |c d| ≤ Cc) → (∀ d, c d ≠ 0 → d.Coprime N) →
      ∀ (l : List (SlotKind × ℕ)) (lo t : ℕ), l.length ≤ 6 → (∀ f ∈ l, ¬ IsMed N δ f) →
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo → lo ≤ t → t ≤ 2 * lo + 1 →
        (N : ℝ) / Real.log N ^ B ≤ lo → t - 1 < N →
        |wErr N Q c (cutAF lo t (prodFac (Lichtman.z0 N) (hbY lo) l))| ≤
          (N : ℝ) / Real.log N ^ A := by
  exact noMedium1_proved hB hδ hδ1

/-- **No medium factor, rank two** (one long smooth factor in each slot). -/
theorem noMedium2 {B δ Cc A : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : ℕ) (c : ℕ → ℝ), (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
      (∀ d, |c d| ≤ Cc) → (∀ d, c d ≠ 0 → d.Coprime N) →
      ∀ (l₁ l₂ : List (SlotKind × ℕ)) (lo₁ t₁ lo₂ t₂ : ℕ), l₁.length ≤ 6 → l₂.length ≤ 6 →
        (∀ f ∈ l₁, ¬ IsMed N δ f) → (∀ f ∈ l₂, ¬ IsMed N δ f) →
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo₁ → lo₁ ≤ t₁ → t₁ ≤ 2 * lo₁ + 1 →
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo₂ → lo₂ ≤ t₂ → t₂ ≤ 2 * lo₂ + 1 →
        (N : ℝ) / Real.log N ^ B ≤ (lo₁ : ℝ) * lo₂ → (t₁ - 1) * (t₂ - 1) < N →
        |wErr N Q c (cutAF lo₁ t₁ (prodFac (Lichtman.z0 N) (hbY lo₁) l₁) *
            cutAF lo₂ t₂ (prodFac (Lichtman.z0 N) (hbY lo₂) l₂))| ≤
          (N : ℝ) / Real.log N ^ A := by
  exact noMedium2_proved hB hδ hδ1

end Goldbach1745928.V7.Transfer
