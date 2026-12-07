import Goldbach1745928.V7.Transfer.DistGroups

/-!
# Expanding a Dirichlet product against a test function

`∑_{d ≤ R} (f * g)(d) F(d) = ∑_{x ∈ S} ∑_{y ∈ T} f(x) g(y) F(xy)` for `f, g` supported in
finite sets `S, T` of positive integers with all products `≤ R`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem mul_apply_supp (f g : ArithmeticFunction ℝ) {S T : Finset ℕ}
    (hf : ∀ x, f x ≠ 0 → x ∈ S) (hg : ∀ y, g y ≠ 0 → y ∈ T) {n : ℕ} (hn : n ≠ 0) :
    (f * g) n = ∑ x ∈ S, ∑ y ∈ T, if x * y = n then f x * g y else 0 := by
  rw [ArithmeticFunction.mul_apply, ← Finset.sum_product' (f := fun x y =>
    if x * y = n then f x * g y else 0), ← Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun p hp => ?_) (fun p hp hp' => ?_)
  · obtain ⟨_, h⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨h, hn⟩
  · obtain ⟨h, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    by_cases h1 : f p.1 = 0
    · rw [h1, zero_mul]
    · by_cases h2 : g p.2 = 0
      · rw [h2, mul_zero]
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf _ h1, hg _ h2⟩, h⟩) hp'

theorem sum_mul_apply (f g : ArithmeticFunction ℝ) {S T : Finset ℕ}
    (hf : ∀ x, f x ≠ 0 → x ∈ S) (hg : ∀ y, g y ≠ 0 → y ∈ T) {R : ℕ}
    (hR : ∀ x ∈ S, ∀ y ∈ T, 1 ≤ x * y ∧ x * y ≤ R) (F : ℕ → ℝ) :
    ∑ d ∈ Icc 1 R, (f * g) d * F d = ∑ x ∈ S, ∑ y ∈ T, f x * g y * F (x * y) := by
  rw [Finset.sum_congr rfl fun d hd => by
    rw [mul_apply_supp f g hf hg (by have := (Finset.mem_Icc.mp hd).1; omega), Finset.sum_mul]]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_ite_eq (Icc 1 R) (x * y) (fun d => f x * g y * F d),
    if_pos (Finset.mem_Icc.mpr (hR x hx y hy))]

end Goldbach1745928.V7.Transfer
