import Goldbach1745928.V7.Transfer.LowerFLGrid

/-!
# Upper certificate (A): grid sums below an integral (statement, for sowon)

`GridIntegralUpper`: for selected grid boxes of a compact `K ⊆ D` (entries `≥ h > 0`), if the
box values satisfy `v_j ≤ g(t)·∏t` on the box, then `∑_j ∏log(b/a) · v_j ≤ ∫_D g`
(`g ≥ 0` integrable on `D`). Use `integral_box_inv_prod` (`∏ log(b/a) = ∫_B 1/∏t`),
disjointness `gridBox_disjoint`, `gridBox_set_sub`.
To be proved by sowon as `gridIntegralUpper_proved : GridIntegralUpper`.
-/

open MeasureTheory

namespace Goldbach1745928.V7.Transfer

def GridIntegralUpper : Prop :=
  ∀ (r : ℕ) (K D : Set (Fin r → ℝ)) (g : (Fin r → ℝ) → ℝ) (h : ℝ) (M : ℕ)
    (v : (Fin r → ℕ) → ℝ), 0 < h → 0 < M → K ⊆ D → MeasurableSet D → IsCompact K →
    (∀ t ∈ K, ∀ i, h ≤ t i) → IntegrableOn g D → (∀ t ∈ D, 0 ≤ g t) →
    (∀ j ∈ gridSel M K, ∀ t ∈ (gridBox M j).set, v j ≤ g t * ∏ i, t i) →
    ∑ j ∈ gridSel M K, (∏ i, Real.log ((gridBox M j).b i / (gridBox M j).a i)) * v j ≤
      ∫ t in D, g t

end Goldbach1745928.V7.Transfer
