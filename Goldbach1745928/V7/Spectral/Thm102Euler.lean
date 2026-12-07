import Mathlib

/-!
# Spectral layer, Theorem 10.2: derivatives of `F ∘ exp` (owner: yuju)

With the Euler operator `θF(x) = x F'(x)`:
`(F ∘ exp)^{(k)} = (θ^k F) ∘ exp` (`iteratedDeriv_comp_exp`), and
`θ⁴F = xF' + 7x²F'' + 6x³F''' + x⁴F''''` (`eulerOp_four`).
Used for the decay of the Fourier coefficients of `u(e^ℓ)` and `v̂(e^y)` (Mellin variables
`log c`, `log ξ`) in the separation of variables for Theorem 10.2.
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- Euler operator `θF(x) = x F'(x)`. -/
def eulerOp (F : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * deriv F x

lemma eulerOp_contDiff {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (eulerOp F) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv F) := by
    have := hF.iterate_deriv 1
    simpa using this
  exact (Complex.ofRealCLM.contDiff).mul hd

lemma eulerOp_iter_contDiff {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (eulerOp^[k] F) := by
  induction k with
  | zero => simpa using hF
  | succ k ih => rw [Function.iterate_succ_apply']; exact eulerOp_contDiff ih

lemma deriv_comp_exp {F : ℝ → ℂ} (hF : Differentiable ℝ F) :
    deriv (fun ℓ => F (Real.exp ℓ)) = fun ℓ => eulerOp F (Real.exp ℓ) := by
  funext ℓ
  have h := ((hF (Real.exp ℓ)).hasDerivAt.scomp ℓ (Real.hasDerivAt_exp ℓ))
  rw [show (fun ℓ => F (Real.exp ℓ)) = F ∘ Real.exp from rfl, h.deriv, eulerOp]
  simp [Complex.real_smul]

/-- `(F ∘ exp)^{(k)} = (θ^k F) ∘ exp`. -/
theorem iteratedDeriv_comp_exp {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (k : ℕ) :
    iteratedDeriv k (fun ℓ => F (Real.exp ℓ)) = fun ℓ => (eulerOp^[k] F) (Real.exp ℓ) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', deriv_comp_exp (hF.differentiable (by simp)),
      ih (eulerOp_contDiff hF), Function.iterate_succ_apply]

lemma iteratedDeriv_succ_eq_deriv (F : ℝ → ℂ) (k : ℕ) :
    iteratedDeriv (k + 1) F = deriv (iteratedDeriv k F) := iteratedDeriv_succ

/-- `θ⁴F = xF' + 7x²F'' + 6x³F''' + x⁴F''''`. -/
theorem eulerOp_four {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : ℝ) :
    (eulerOp^[4] F) x = (x : ℂ) * iteratedDeriv 1 F x + 7 * (x : ℂ) ^ 2 * iteratedDeriv 2 F x +
      6 * (x : ℂ) ^ 3 * iteratedDeriv 3 F x + (x : ℂ) ^ 4 * iteratedDeriv 4 F x := by
  have hD : ∀ k, Differentiable ℝ (iteratedDeriv k F) := fun k =>
    hF.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k)
  have hX : ∀ y : ℝ, HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := fun y =>
    (hasDerivAt_id y).ofReal_comp
  have hd : ∀ k y, HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F y) y := by
    intro k y; rw [iteratedDeriv_succ]; exact (hD k y).hasDerivAt
  -- θF, θ²F, θ³F as explicit functions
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
  have e4 : eulerOp (fun y : ℝ => (y : ℂ) * iteratedDeriv 1 F y +
        3 * (y : ℂ) ^ 2 * iteratedDeriv 2 F y + (y : ℂ) ^ 3 * iteratedDeriv 3 F y) =
      fun y : ℝ => (y : ℂ) * iteratedDeriv 1 F y + 7 * (y : ℂ) ^ 2 * iteratedDeriv 2 F y +
        6 * (y : ℂ) ^ 3 * iteratedDeriv 3 F y + (y : ℂ) ^ 4 * iteratedDeriv 4 F y := by
    funext y
    have h : HasDerivAt (fun z : ℝ => (z : ℂ) * iteratedDeriv 1 F z +
        3 * (z : ℂ) ^ 2 * iteratedDeriv 2 F z + (z : ℂ) ^ 3 * iteratedDeriv 3 F z) _ y :=
      (((hX y).mul (hd 1 y)).add ((((hX y).pow 2).const_mul 3).mul (hd 2 y))).add
        (((hX y).pow 3).mul (hd 3 y))
    rw [eulerOp, h.deriv]
    simp only [Nat.cast_ofNat, Pi.pow_apply]; ring
  show eulerOp (eulerOp (eulerOp (eulerOp F))) x = _
  rw [e1, e2, e3, e4]

/-- `θ⁵F = xF' + 15x²F'' + 25x³F''' + 10x⁴F'''' + x⁵F⁽⁵⁾`. -/
theorem eulerOp_five {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : ℝ) :
    (eulerOp^[5] F) x = (x : ℂ) * iteratedDeriv 1 F x + 15 * (x : ℂ) ^ 2 * iteratedDeriv 2 F x +
      25 * (x : ℂ) ^ 3 * iteratedDeriv 3 F x + 10 * (x : ℂ) ^ 4 * iteratedDeriv 4 F x +
      (x : ℂ) ^ 5 * iteratedDeriv 5 F x := by
  have hD : ∀ k, Differentiable ℝ (iteratedDeriv k F) := fun k =>
    hF.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k)
  have hX : ∀ y : ℝ, HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := fun y =>
    (hasDerivAt_id y).ofReal_comp
  have hd : ∀ k y, HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F y) y := by
    intro k y; rw [iteratedDeriv_succ]; exact (hD k y).hasDerivAt
  have e4 : eulerOp^[4] F = fun y : ℝ => (y : ℂ) * iteratedDeriv 1 F y +
      7 * (y : ℂ) ^ 2 * iteratedDeriv 2 F y + 6 * (y : ℂ) ^ 3 * iteratedDeriv 3 F y +
      (y : ℂ) ^ 4 * iteratedDeriv 4 F y := by
    funext y; exact eulerOp_four hF y
  rw [Function.iterate_succ_apply', e4]
  have h : HasDerivAt (fun z : ℝ => (z : ℂ) * iteratedDeriv 1 F z +
      7 * (z : ℂ) ^ 2 * iteratedDeriv 2 F z + 6 * (z : ℂ) ^ 3 * iteratedDeriv 3 F z +
      (z : ℂ) ^ 4 * iteratedDeriv 4 F z) _ x :=
    ((((hX x).mul (hd 1 x)).add ((((hX x).pow 2).const_mul 7).mul (hd 2 x))).add
      ((((hX x).pow 3).const_mul 6).mul (hd 3 x))).add (((hX x).pow 4).mul (hd 4 x))
  rw [eulerOp, h.deriv]
  simp only [Nat.cast_ofNat, Pi.pow_apply]; ring

end Thm102S

end Goldbach1745928.V7.Spectral
