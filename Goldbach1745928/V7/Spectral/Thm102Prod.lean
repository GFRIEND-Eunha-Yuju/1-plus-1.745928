import Goldbach1745928.V7.Spectral.Thm102

/-!
# Theorem 10.2, leaf: the dual weight of a product weight (owner: yuju)

For `g(x) = ∏ᵢ φᵢ(xᵢ)`:
`ǧ(c,m,n,r,s) = (sc)⁻¹ φ₀(c) φ₂(n) φ₃(r) φ₄(s) φ̂₁(sgn·m/(sc))`,
`φ̂₁(ξ) = ∫ φ₁(t) e(-ξt) dt`.  This is what makes the separation of variables in the proof
of Theorem 10.2 one-dimensional (see notes/yuju.md, wave 8 plan).
-/

noncomputable section
open Complex Finset
namespace Goldbach1745928.V7.Spectral
namespace Thm102P

/-- `φ̂(ξ) = ∫ φ(t) e(-ξt) dt`. -/
def ft (φ : ℝ → ℂ) (ξ : ℝ) : ℂ := ∫ t : ℝ, φ t * eAdd (-(ξ * t))

theorem dualWeight_prod {g : (Fin 5 → ℝ) → ℂ} {φ : Fin 5 → ℝ → ℂ}
    (hg : ∀ x, g x = ∏ i, φ i (x i)) (sgn : ℤ) (c m n r s : ℕ) :
    dualWeight g sgn c m n r s =
      (1 / ((s : ℂ) * c)) * (φ 0 c * φ 2 n * φ 3 r * φ 4 s) *
        ft (φ 1) ((sgn : ℝ) * m / ((s : ℝ) * c)) := by
  unfold dualWeight ft
  rw [mul_assoc]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [hg, Fin.prod_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
  simp
  rw [show -((sgn : ℝ) * m * t) / ((s : ℝ) * c) = -((sgn : ℝ) * m / ((s : ℝ) * c) * t) by ring]
  ring

end Thm102P
end Goldbach1745928.V7.Spectral
