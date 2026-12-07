import Goldbach1745928.V7.Transfer.UpperFLV
import Goldbach1745928.V7.Transfer.LowerFLGrid

/-!
# Upper certificate (A): two analytic leaves (statements, for sowon)

* `BoxValueClose`: uniform continuity of `(x, y) ↦ nc·vF(x/y)/y` near the region
  `h ≤ y ≤ 1`, `(1+c) y ≤ x ≤ 1` (vF is continuous on `[1, ∞)`: `sieveProfiles_vF_vf.upper_cont`;
  for `δ₁ ≤ c h / 4` the perturbed point stays in `x/y ≥ 1`, `y ≥ h/2`; uniform continuity on a
  compact set).
* `BadXlimLe`: grid boxes with lower corners `≥ h` have `∑ ∏ log(b/a) ≤ (1/h)^r vol(⋃ boxes)`
  (`log(b/a) ≤ (b-a)/a`, disjoint grid boxes `gridBox_disjoint`).
To be proved by sowon as `boxValueClose_proved`, `badXlimLe_proved`.
-/

open MeasureTheory

namespace Goldbach1745928.V7.Transfer

def BoxValueClose : Prop :=
  ∀ c h η₁ : ℝ, 0 < c → 0 < h → 0 < η₁ → ∃ δ₁ > 0, ∀ x y x' y' : ℝ, h ≤ y' → y' ≤ 1 →
    (1 + c) * y' ≤ x' → x' ≤ 1 → |x - x'| ≤ δ₁ → |y - y'| ≤ δ₁ →
      Sieve.normConst * Sieve.vF (x / y) / y ≤ Sieve.normConst * Sieve.vF (x' / y') / y' + η₁

def BadXlimLe : Prop :=
  ∀ (r M : ℕ) (s : Finset (Fin r → ℕ)) (h : ℝ), 0 < M → 0 < h →
    (∀ j ∈ s, ∀ i, h ≤ (gridBox M j).a i) →
    ∑ j ∈ s, ∏ i, Real.log ((gridBox M j).b i / (gridBox M j).a i) ≤
      (1 / h) ^ r * (volume (⋃ j ∈ s, (gridBox M j).set)).toReal

end Goldbach1745928.V7.Transfer
