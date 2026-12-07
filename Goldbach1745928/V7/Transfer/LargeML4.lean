import Goldbach1745928.V7.Transfer.LargeML3
import Goldbach1745928.V7.Transfer.DistSmallPiece

/-!
# V7 §3.8: one dyadic piece of a medium cell, via Lichtman Proposition 5.2
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.V7.Lichtman

/-- The conclusion of Proposition 5.2 with `c₀ = 1` and Siegel–Walfisz data `(B, K)`. -/
def Prop52SpecB (ε A' C X₀ : ℝ) (B : ℕ) (K : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, X₀ ≤ x →
  ∀ N M Q₁ Q₂ Q₃ : ℝ, 1 ≤ N → 1 ≤ M → 1 / 2 ≤ Q₁ → 1 / 2 ≤ Q₂ → 1 / 2 ≤ Q₃ →
    x ≤ 1 * (N * M) → N * M ≤ 1 * x →
  ∀ a : ℤ, a ≠ 0 → (|(a : ℝ)|) < x ^ (1 + ε / 4) →
    Prop52Scales ε x N Q₁ Q₂ Q₃ a →
  ∀ α β γ lam ν : ℕ → ℂ,
    (∀ n, ‖α n‖ ≤ 1) → (∀ m, ‖β m‖ ≤ 1) →
    (∀ q, ‖γ q‖ ≤ 1) → (∀ q, ‖lam q‖ ≤ 1) → (∀ q, ‖ν q‖ ≤ 1) →
    (∀ n, α n ≠ 0 → AllPrimeFactorsGt (z0 x) n) →
    SiegelWalfiszAt α N B K →
    (∀ q, γ q ≠ 0 → q.Coprime a.natAbs) →
    (∀ q, lam q ≠ 0 → q.Coprime a.natAbs) →
    (∀ q, ν q ≠ 0 → q.Coprime a.natAbs) →
    ‖prop52Sum α β γ lam ν N M Q₁ Q₂ Q₃ a‖ ≤ C * x / Real.log x ^ A'

/-- One dyadic piece is `G³ λ` times Lichtman's weighted sum. -/
theorem mpiece_eq_prop52Sum (N r : ℕ) (α : ℕ → ℝ) (αC : ℕ → ℂ) {lam : ℝ}
    (hα : ∀ n, ((α n : ℝ) : ℂ) = (lam : ℂ) * αC n) (β A B C : ℕ → ℝ) {G : ℝ} (hG : G ≠ 0)
    (r₁ r₂ r₃ r₄ : ℕ) :
    ((mpiece N r α β A B C r₁ r₂ r₃ r₄ : ℝ) : ℂ) =
      ((G ^ 3 * lam : ℝ) : ℂ) *
        prop52Sum αC (fun m => ((β m : ℝ) : ℂ))
          (fun q => ((A q / G : ℝ) : ℂ)) (fun q => ((B q / G : ℝ) : ℂ))
          (fun q => ((C q / G : ℝ) : ℂ)) ((2 : ℝ) ^ r / 2) ((2 : ℝ) ^ r₄ / 2)
          ((2 : ℝ) ^ r₁ / 2) ((2 : ℝ) ^ r₂ / 2) ((2 : ℝ) ^ r₃ / 2) (N : ℤ) := by
  unfold mpiece prop52Sum lichtmanDelta dy
  simp_rw [← kern_cast]
  push_cast
  simp_rw [hα]
  have hG' : (G : ℂ) ≠ 0 := by exact_mod_cast hG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₃ _ => ?_
  rw [Finset.sum_comm (s := dyadic ((2 : ℝ) ^ r / 2))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  field_simp

end Goldbach1745928.V7.Transfer
