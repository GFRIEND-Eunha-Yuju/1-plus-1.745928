import Goldbach1745928.V7.Transfer.UpperBadStmt

/-!
# Upper certificate (A): inner compact piece and grid cover (statements, for sowon)

* `UpperInnerK`: a compact `K ⊆ D \ W` with null frontier and `vol(D \ K) < ε`
  (as in `exists_goodLowerPiece`: `exists_inner_compact_null_frontier` on
  `interior D \ W`; `D \ (interior D \ W) ⊆ frontier D ∪ W` is null).
* `GridCover`: every `t ∈ D` (entries in `(0,1]`) lies in a box `gridBox M jm` with
  `jm ∈ gridSel M K ∪ badSel M D K` (`jm_i = ⌈M t_i⌉ - 1`).
To be proved by sowon as `upperInnerK_proved`, `gridCover_proved`.
-/

open MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Transfer

def UpperInnerK : Prop :=
  ∀ (r : ℕ) (m : MarkedTerm r) (h : ℝ), m.Regular h → ∀ ε : ℝ, 0 < ε →
    ∃ K : Set (Fin r → ℝ), IsCompact K ∧ volume (frontier K) = 0 ∧ K ⊆ m.D \ m.W ∧
      volume (m.D \ K) < ENNReal.ofReal ε

def GridCover : Prop :=
  ∀ (r : ℕ) (D K : Set (Fin r → ℝ)) (M : ℕ), 0 < M → (∀ t ∈ D, ∀ i, 0 < t i ∧ t i ≤ 1) →
    ∀ t ∈ D, ∃ jm ∈ gridSel M K ∪ badSel M D K, t ∈ (gridBox M jm).set

end Goldbach1745928.V7.Transfer
