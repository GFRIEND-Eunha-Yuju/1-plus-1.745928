import Goldbach1745928.V7.Weight.CertCore

/-!
# Two-variable polynomials as monomial lists, with exact interval integration

`P = [(c, a, b), …]` denotes `∑ c xᵃ yᵇ`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

abbrev CPoly := List (ℚ × ℕ × ℕ)

/-- Evaluation `∑ c xᵃ yᵇ` (in `ℝ`). -/
noncomputable def CPoly.eval (P : CPoly) (x y : ℝ) : ℝ :=
  (P.map fun m => (m.1 : ℝ) * x ^ m.2.1 * y ^ m.2.2).sum

/-- Product of monomial lists. -/
def CPoly.mul (P Q : CPoly) : CPoly :=
  P.flatMap fun m => Q.map fun n => (m.1 * n.1, m.2.1 + n.2.1, m.2.2 + n.2.2)

/-- Affine form `k₀ + k₁ x + k₂ y`. -/
def CPoly.aff (k0 k1 k2 : ℚ) : CPoly := [(k0, 0, 0), (k1, 1, 0), (k2, 0, 1)]

/-- `y ↦ ∫ₚ^q · dy`, result in `x` only. -/
def CPoly.intY (P : CPoly) (p q : ℚ) : CPoly :=
  P.map fun m => (m.1 * (q ^ (m.2.2 + 1) - p ^ (m.2.2 + 1)) / (m.2.2 + 1), m.2.1, 0)

/-- `y ↦ ∫ₚ^x · dy`, result in `x` only. -/
def CPoly.intYDiag (P : CPoly) (p : ℚ) : CPoly :=
  P.flatMap fun m => [(m.1 / (m.2.2 + 1), m.2.1 + m.2.2 + 1, 0),
    (-(m.1 * p ^ (m.2.2 + 1)) / (m.2.2 + 1), m.2.1, 0)]

/-- `∫ₚ^q · dx` of a polynomial in `x` (the `y`-exponents are ignored, i.e. evaluated at `y = 1`). -/
def CPoly.intX (P : CPoly) (p q : ℚ) : ℚ :=
  (P.map fun m => m.1 * (q ^ (m.2.1 + 1) - p ^ (m.2.1 + 1)) / (m.2.1 + 1)).sum

theorem CPoly.eval_nil (x y : ℝ) : CPoly.eval [] x y = 0 := by simp [CPoly.eval]

theorem CPoly.eval_cons (m : ℚ × ℕ × ℕ) (P : CPoly) (x y : ℝ) :
    CPoly.eval (m :: P) x y = (m.1 : ℝ) * x ^ m.2.1 * y ^ m.2.2 + CPoly.eval P x y := by
  simp [CPoly.eval]

theorem CPoly.eval_append (P Q : CPoly) (x y : ℝ) :
    CPoly.eval (P ++ Q) x y = CPoly.eval P x y + CPoly.eval Q x y := by
  simp [CPoly.eval]

theorem CPoly.eval_map_monomial (m : ℚ × ℕ × ℕ) (Q : CPoly) (x y : ℝ) :
    CPoly.eval (Q.map fun n => (m.1 * n.1, m.2.1 + n.2.1, m.2.2 + n.2.2)) x y =
      (m.1 : ℝ) * x ^ m.2.1 * y ^ m.2.2 * CPoly.eval Q x y := by
  induction Q with
  | nil => simp [CPoly.eval]
  | cons n Q ihQ =>
    simp only [List.map_cons, CPoly.eval_cons] at ihQ ⊢
    rw [ihQ, mul_add]
    push_cast
    ring

theorem CPoly.eval_mul (P Q : CPoly) (x y : ℝ) :
    CPoly.eval (CPoly.mul P Q) x y = CPoly.eval P x y * CPoly.eval Q x y := by
  induction P with
  | nil => simp [CPoly.mul, CPoly.eval]
  | cons m P ih =>
    have : CPoly.mul (m :: P) Q =
        (Q.map fun n => (m.1 * n.1, m.2.1 + n.2.1, m.2.2 + n.2.2)) ++ CPoly.mul P Q := by
      simp [CPoly.mul]
    rw [this, CPoly.eval_append, ih, CPoly.eval_cons, add_mul, CPoly.eval_map_monomial]

theorem CPoly.eval_aff (k0 k1 k2 : ℚ) (x y : ℝ) :
    CPoly.eval (CPoly.aff k0 k1 k2) x y = k0 + k1 * x + k2 * y := by
  simp [CPoly.aff, CPoly.eval]; ring

theorem CPoly.continuous_eval (P : CPoly) : Continuous fun z : ℝ × ℝ => CPoly.eval P z.1 z.2 := by
  induction P with
  | nil => simp [CPoly.eval]; exact continuous_const
  | cons m P ih =>
    simp only [CPoly.eval_cons]
    exact (by fun_prop : Continuous fun z : ℝ × ℝ => (m.1 : ℝ) * z.1 ^ m.2.1 * z.2 ^ m.2.2).add ih

theorem CPoly.integral_monomial (c : ℝ) (a b : ℕ) (x p q : ℝ) :
    ∫ y in p..q, c * x ^ a * y ^ b = c * x ^ a * ((q ^ (b + 1) - p ^ (b + 1)) / (b + 1)) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]

theorem CPoly.integral_eval_y (P : CPoly) (x p q : ℝ) :
    ∫ y in p..q, CPoly.eval P x y = ∑' _ : Unit, 0 + (P.map fun m =>
      (m.1 : ℝ) * x ^ m.2.1 * ((q ^ (m.2.2 + 1) - p ^ (m.2.2 + 1)) / (m.2.2 + 1))).sum := by
  simp only [tsum_zero, zero_add]
  induction P with
  | nil => simp [CPoly.eval]
  | cons m P ih =>
    simp only [CPoly.eval_cons, List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable
          exact (CPoly.continuous_eval P).comp (by fun_prop : Continuous fun y : ℝ => (x, y))),
      CPoly.integral_monomial, ih]

theorem CPoly.integral_intY (P : CPoly) (x : ℝ) (p q : ℚ) :
    ∫ y in (p:ℝ)..(q:ℝ), CPoly.eval P x y = CPoly.eval (P.intY p q) x 1 := by
  rw [CPoly.integral_eval_y]
  simp only [tsum_zero, zero_add, CPoly.intY, CPoly.eval, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp, one_pow, mul_one]
  push_cast
  ring

theorem CPoly.integral_intYDiag (P : CPoly) (x : ℝ) (p : ℚ) :
    ∫ y in (p:ℝ)..x, CPoly.eval P x y = CPoly.eval (P.intYDiag p) x 1 := by
  rw [CPoly.integral_eval_y]
  simp only [tsum_zero, zero_add]
  induction P with
  | nil => simp [CPoly.intYDiag, CPoly.eval]
  | cons m P ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    have : CPoly.intYDiag (m :: P) p = [(m.1 / (m.2.2 + 1), m.2.1 + m.2.2 + 1, 0),
        (-(m.1 * p ^ (m.2.2 + 1)) / (m.2.2 + 1), m.2.1, 0)] ++ CPoly.intYDiag P p := by
      simp [CPoly.intYDiag]
    rw [this, CPoly.eval_append]
    simp only [CPoly.eval_cons, CPoly.eval_nil]
    push_cast
    have h1 : ((m.2.2 : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem CPoly.integral_intX (P : CPoly) (p q : ℚ) :
    ∫ x in (p:ℝ)..(q:ℝ), CPoly.eval P x 1 = (P.intX p q : ℝ) := by
  induction P with
  | nil => simp [CPoly.eval, CPoly.intX]
  | cons m P ih =>
    have hc : Continuous fun x : ℝ => CPoly.eval P x 1 :=
      (CPoly.continuous_eval P).comp (by fun_prop : Continuous fun x : ℝ => (x, (1:ℝ)))
    simp only [CPoly.eval_cons, one_pow, mul_one]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (hc.intervalIntegrable _ _), ih, intervalIntegral.integral_const_mul, integral_pow]
    simp only [CPoly.intX, List.map_cons, List.sum_cons]
    push_cast
    ring

end Goldbach1745928.V7.Weight
