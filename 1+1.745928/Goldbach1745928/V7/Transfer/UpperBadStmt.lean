import Goldbach1745928.V7.Transfer.LowerFLGrid

/-!
# Upper certificate (A), E3: boundary ("bad") mark boxes have small volume (statement)

`badSel M D K`: grid boxes of mesh `1/M` meeting `D` that are not selected for `K`
(their enlargement `∏[j/M, (j+2)/M]` is not inside `K`).  If `K ⊆ D` is compact with null
frontier, `D ⊆ [h,1]^r` has null frontier and `vol(D \ K) < ε`, then for all large `M`
the bad boxes have total volume `< ε`.
(Idea: their union lies in `{x | infDist x D ≤ 3/M ∧ infDist x Kᶜ ≤ 3/M}`, which decreases
to `closure D ∩ closure Kᶜ ⊆ (D \ K) ∪ frontier D ∪ frontier K`.)
To be proved by sowon as `bad_boxes_small_proved : BadBoxesSmall` in `Transfer/UpperBadE3.lean`.
-/

open MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Transfer

/-- Grid boxes meeting `D` but not selected for `K`. -/
noncomputable def badSel {r : ℕ} (M : ℕ) (D K : Set (Fin r → ℝ)) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range M).filter fun j =>
    ((gridBox M j).set ∩ D).Nonempty ∧ j ∉ gridSel M K

/-- Statement of E3 (bad boxes); sowon proves `bad_boxes_small_proved : BadBoxesSmall`. -/
def BadBoxesSmall : Prop :=
  ∀ (r : ℕ) (D K : Set (Fin r → ℝ)) (h : ℝ), 0 < h → (∀ t ∈ D, ∀ i, h ≤ t i ∧ t i ≤ 1) →
    volume (frontier D) = 0 → IsCompact K → volume (frontier K) = 0 → K ⊆ D →
    ∀ ε : ℝ≥0∞, volume (D \ K) < ε →
      ∃ M₀ : ℕ, ∀ M ≥ M₀, volume (⋃ j ∈ badSel M D K, (gridBox M j).set) < ε

/-- Statement of uniform upper legality on a compact `K ⊆ D \ W` (as
`uniformLowerLegal_of_compact`); sowon proves `uniformUpperLegal_proved : UniformUpperLegalStmt`
in `Transfer/UpperBadE3.lean`. -/
def UniformUpperLegalStmt : Prop :=
  ∀ (r k : ℕ) (m : MarkedTerm r), m.UpperHyp k → ∀ K : Set (Fin r → ℝ), IsCompact K →
    K ⊆ m.D \ m.W → ContinuousOn m.T K → ContinuousOn m.z K →
    ∀ lam > 0, ∃ δ₀ > 0, ∃ ρ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t ∈ K, ∀ t', dist t' t < ρ →
      LegalLevel δ k true (m.T t - lam) (List.ofFn t') (m.z t - lam)

end Goldbach1745928.V7.Transfer
