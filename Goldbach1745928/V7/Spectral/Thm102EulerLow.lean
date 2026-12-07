import Goldbach1745928.V7.Spectral.Thm102Euler

/-!
# Spectral layer, Theorem 10.2: `θ^i F` for `i ≤ 4` and a uniform bound (owner: yuju)

`θF = xF'`, `θ²F = xF' + x²F''`, `θ³F = xF' + 3x²F'' + x³F'''` (`eulerOp_iter_formula`),
and if `|x^p F^{(p)}(x)| ≤ A` for `p ≤ 5` then `|θ^i F(x)| ≤ 52 A` for `i ≤ 5`
(`eulerOp_iter_bound`).
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

theorem eulerOp_iter_formula {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : ℝ) :
    (eulerOp^[1] F) x = (x : ℂ) * iteratedDeriv 1 F x ∧
    (eulerOp^[2] F) x = (x : ℂ) * iteratedDeriv 1 F x + (x : ℂ) ^ 2 * iteratedDeriv 2 F x ∧
    (eulerOp^[3] F) x = (x : ℂ) * iteratedDeriv 1 F x + 3 * (x : ℂ) ^ 2 * iteratedDeriv 2 F x +
      (x : ℂ) ^ 3 * iteratedDeriv 3 F x := by
  have hD : ∀ k, Differentiable ℝ (iteratedDeriv k F) := fun k =>
    hF.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k)
  have hX : ∀ y : ℝ, HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := fun y =>
    (hasDerivAt_id y).ofReal_comp
  have hd : ∀ k y, HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F y) y := by
    intro k y; rw [iteratedDeriv_succ]; exact (hD k y).hasDerivAt
  have e1 : eulerOp F = fun y : ℝ => (y : ℂ) * iteratedDeriv 1 F y := by
    funext y; simp [eulerOp, iteratedDeriv_one]
  have e2 : eulerOp (fun y : ℝ => (y : ℂ) * iteratedDeriv 1 F y) =
      fun y : ℝ => (y : ℂ) * iteratedDeriv 1 F y + (y : ℂ) ^ 2 * iteratedDeriv 2 F y := by
    funext y
    have h : HasDerivAt (fun z : ℝ => (z : ℂ) * iteratedDeriv 1 F z) _ y := (hX y).mul (hd 1 y)
    rw [eulerOp, h.deriv]; ring
  have e3 : eulerOp (fun y : ℝ => (y : ℂ) * iteratedDeriv 1 F y + (y : ℂ) ^ 2 * iteratedDeriv 2 F y) =
      fun y : ℝ => (y : ℂ) * iteratedDeriv 1 F y + 3 * (y : ℂ) ^ 2 * iteratedDeriv 2 F y +
        (y : ℂ) ^ 3 * iteratedDeriv 3 F y := by
    funext y
    have h : HasDerivAt (fun z : ℝ => (z : ℂ) * iteratedDeriv 1 F z +
        (z : ℂ) ^ 2 * iteratedDeriv 2 F z) _ y :=
      ((hX y).mul (hd 1 y)).add (((hX y).pow 2).mul (hd 2 y))
    rw [eulerOp, h.deriv]
    simp only [Nat.cast_ofNat, Pi.pow_apply]; ring
  refine ⟨?_, ?_, ?_⟩
  · show eulerOp F x = _; rw [e1]
  · show eulerOp (eulerOp F) x = _; rw [e1, e2]
  · show eulerOp (eulerOp (eulerOp F)) x = _; rw [e1, e2, e3]

theorem eulerOp_iter_bound {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {x A : ℝ}
    (h : ∀ p : ℕ, p ≤ 5 → ‖(x : ℂ) ^ p * iteratedDeriv p F x‖ ≤ A) :
    ∀ i : ℕ, i ≤ 5 → ‖(eulerOp^[i] F) x‖ ≤ 52 * A := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (h 0 (by norm_num))
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  simp only [pow_zero, one_mul, iteratedDeriv_zero, pow_one] at h0 h1
  obtain ⟨f1, f2, f3⟩ := eulerOp_iter_formula hF x
  have n3 : ∀ z : ℂ, ‖3 * z‖ ≤ 3 * ‖z‖ := fun z => by rw [norm_mul]; norm_num
  have n7 : ∀ z : ℂ, ‖7 * z‖ ≤ 7 * ‖z‖ := fun z => by rw [norm_mul]; norm_num
  have n6 : ∀ z : ℂ, ‖6 * z‖ ≤ 6 * ‖z‖ := fun z => by rw [norm_mul]; norm_num
  have nc : ∀ (c : ℕ) (z : ℂ), ‖(c : ℂ) * z‖ ≤ c * ‖z‖ := fun c z => by
    rw [norm_mul, Complex.norm_natCast]
  intro i hi
  interval_cases i
  · simp only [Function.iterate_zero, id]; linarith
  · rw [f1]; linarith
  · rw [f2]; linarith [norm_add_le ((x : ℂ) * iteratedDeriv 1 F x)
      ((x : ℂ) ^ 2 * iteratedDeriv 2 F x)]
  · rw [f3, mul_assoc 3]
    linarith [norm_add_le ((x : ℂ) * iteratedDeriv 1 F x + 3 * ((x : ℂ) ^ 2 *
      iteratedDeriv 2 F x)) ((x : ℂ) ^ 3 * iteratedDeriv 3 F x),
      norm_add_le ((x : ℂ) * iteratedDeriv 1 F x) (3 * ((x : ℂ) ^ 2 * iteratedDeriv 2 F x)),
      n3 ((x : ℂ) ^ 2 * iteratedDeriv 2 F x)]
  · rw [eulerOp_four hF x, mul_assoc 7, mul_assoc 6]
    linarith [norm_add_le ((x : ℂ) * iteratedDeriv 1 F x + 7 * ((x : ℂ) ^ 2 *
      iteratedDeriv 2 F x) + 6 * ((x : ℂ) ^ 3 * iteratedDeriv 3 F x))
      ((x : ℂ) ^ 4 * iteratedDeriv 4 F x),
      norm_add_le ((x : ℂ) * iteratedDeriv 1 F x + 7 * ((x : ℂ) ^ 2 * iteratedDeriv 2 F x))
        (6 * ((x : ℂ) ^ 3 * iteratedDeriv 3 F x)),
      norm_add_le ((x : ℂ) * iteratedDeriv 1 F x) (7 * ((x : ℂ) ^ 2 * iteratedDeriv 2 F x)),
      n7 ((x : ℂ) ^ 2 * iteratedDeriv 2 F x), n6 ((x : ℂ) ^ 3 * iteratedDeriv 3 F x)]
  · rw [eulerOp_five hF x, mul_assoc 15, mul_assoc 25, mul_assoc 10]
    have c15 := nc 15 ((x : ℂ) ^ 2 * iteratedDeriv 2 F x)
    have c25 := nc 25 ((x : ℂ) ^ 3 * iteratedDeriv 3 F x)
    have c10 := nc 10 ((x : ℂ) ^ 4 * iteratedDeriv 4 F x)
    push_cast at c15 c25 c10
    linarith [norm_add_le ((x : ℂ) * iteratedDeriv 1 F x + 15 * ((x : ℂ) ^ 2 *
      iteratedDeriv 2 F x) + 25 * ((x : ℂ) ^ 3 * iteratedDeriv 3 F x) +
      10 * ((x : ℂ) ^ 4 * iteratedDeriv 4 F x)) ((x : ℂ) ^ 5 * iteratedDeriv 5 F x),
      norm_add_le ((x : ℂ) * iteratedDeriv 1 F x + 15 * ((x : ℂ) ^ 2 *
      iteratedDeriv 2 F x) + 25 * ((x : ℂ) ^ 3 * iteratedDeriv 3 F x))
        (10 * ((x : ℂ) ^ 4 * iteratedDeriv 4 F x)),
      norm_add_le ((x : ℂ) * iteratedDeriv 1 F x + 15 * ((x : ℂ) ^ 2 * iteratedDeriv 2 F x))
        (25 * ((x : ℂ) ^ 3 * iteratedDeriv 3 F x)),
      norm_add_le ((x : ℂ) * iteratedDeriv 1 F x) (15 * ((x : ℂ) ^ 2 * iteratedDeriv 2 F x))]

end Thm102S

end Goldbach1745928.V7.Spectral
