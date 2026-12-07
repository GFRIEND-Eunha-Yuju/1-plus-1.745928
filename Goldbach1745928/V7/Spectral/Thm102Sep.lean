import Goldbach1745928.V7.Spectral.Thm102Norm
import Goldbach1745928.V7.Spectral.Thm102VExp
import Goldbach1745928.V7.Spectral.Thm102VHat
import Goldbach1745928.V7.Spectral.Thm102Kl
import Goldbach1745928.V7.Spectral.Thm102Bump

/-!
# Spectral layer, Theorem 10.2: separation of variables (owner: yuju)

Statement of the separation identity (plan step (c), notes/yuju.md wave 10) and its
elementary algebraic leaves.

For a product weight with normalized slice `g = u(c) v(t) w(n,r,s)` (`norm_slice`),
`ǧ(c,m,n,r,s) = (sc)⁻¹ u(c) w(n,r,s) v̂(sgn·m/(sc))` (`dualWeight_slice`).  With
`x = 4π√(|a|mn)/(cs√r)`, `P = 4π√|a|/(s√r)` one has `c = P√(mn)/x`, `m/(sc) = x√m/(sP√n)`,
and for `y^{iτ} = eT τ y`:
`c^{iωj} (m/(sc))^{iωk} = (√m)^{iω(j+k)} · P^{iωj} (sP)^{-iωk} (√n)^{iω(j-k)} · x^{iω(k-j)}`.
After a dyadic partition of unity `∑_{ℓ<3} χ(x/(Z₀2^ℓ)) = 1` on the `x`-range
(`Z₀ = P√(MN/2)/(4C)`, `n ∈ (N/2, N]`), the expansions `u(c) = ∑ α_j c^{iωj}` and
`v̂(sgn ξ) = ∑ β_k ξ^{iωk}` (`ω = 2π/10`, `windowed_expansion`) are valid on the support,
and each `(j,k,ℓ)` term is a Kuznetsov-ready bilinear form `blk` with test function
`psiT (ω(k-j)) (Z₀2^ℓ)`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- The frequency step `ω = 2π/10` of `windowed_expansion`. -/
def om : ℝ := 2 * Real.pi / 10

lemma eT_mul (τ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    eT τ (x * y) = eT τ x * eT τ y := by
  unfold eT
  rw [Real.log_mul hx.ne' hy.ne', ← Complex.exp_add]
  congr 1; push_cast; ring

lemma eT_add (τ τ' x : ℝ) : eT (τ + τ') x = eT τ x * eT τ' x := by
  unfold eT
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eT_div (τ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    eT τ (x / y) = eT τ x * eT (-τ) y := by
  unfold eT
  rw [Real.log_div hx.ne' hy.ne', ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The dual weight of a normalized product slice. -/
lemma dualWeight_slice {g : (Fin 5 → ℝ) → ℂ} {u v : ℝ → ℂ} {w : ℝ → ℝ → ℝ → ℂ}
    (hg : ∀ x, g x = u (x 0) * v (x 1) * w (x 2) (x 3) (x 4)) (sgn : ℤ) (c m n r s : ℕ) :
    dualWeight g sgn c m n r s =
      (1 / ((s : ℂ) * c)) * (u c * w n r s) *
        Thm102P.ft v ((sgn : ℝ) * m / ((s : ℝ) * c)) := by
  unfold dualWeight Thm102P.ft
  rw [mul_assoc]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [hg]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
  simp
  rw [show -((sgn : ℝ) * m * t) / ((s : ℝ) * c) = -((sgn : ℝ) * m / ((s : ℝ) * c) * t) by ring]
  ring

/-- Kuznetsov-ready bilinear form at the cusp pair `(∞, 1/s)` of `Γ₀(rs)`:
`∑_{m∼M} ∑_{n∼N/2} A_m B_n ∑_γ γ⁻¹ S_{∞,1/s}(m, a'n; γ) ψ(4π√|a'mn|/γ)`. -/
def blk (r s : ℕ) (a' : ℤ) (M N : ℝ) (A B : ℕ → ℂ) (ψ : ℝ → ℂ) : ℂ :=
  ∑ m ∈ dyadic M, ∑ n ∈ dyadic (N / 2), A m * B n *
    kloostermanSide (r * s) 1 (sigmaCusp r s) m (a' * n) ψ

/-- `P = 4π√|a|/(s√r)`. -/
def Pk (a : ℤ) (r s : ℕ) : ℝ := 4 * Real.pi * Real.sqrt |(a : ℝ)| / (s * Real.sqrt r)

/-- `Z₀ = P√(MN/2)/(4C)`: `x ∈ [2Z₀, 8Z₀]` for `c ∈ (C,2C]`, `m ∼ M`, `n ∈ (N/2, N]`. -/
def Z0 (a : ℤ) (C M N : ℝ) (r s : ℕ) : ℝ := Pk a r s * Real.sqrt (M * N / 2) / (4 * C)

/-- `m`-coefficient of the `(j,k)` term: `(√m)^{iω(j+k)}`. -/
def phaseM (j k : ℤ) (m : ℕ) : ℂ := eT (om * (j + k)) (Real.sqrt m)

/-- `n`-coefficient of the `(j,k,ℓ)` term:
`b_{n,r,s} w(n,r,s) e(-a'n s̄/r) P^{iωj} (sP)^{-iωk} (√n)^{iω(j-k)} Z^{iω(k-j)}`,
`Z = Z₀ 2^ℓ`, `a' = sgn·a`. -/
def phaseN (b : ℕ → ℕ → ℕ → ℂ) (w : ℝ → ℝ → ℝ → ℂ) (a' a : ℤ) (C M N : ℝ) (j k : ℤ)
    (ℓ r s n : ℕ) : ℂ :=
  b n r s * w n r s * eAdd (-(((a' * n * (invMod s r : ℕ) : ℤ) : ℝ) / r)) *
    eT (om * j) (Pk a r s) * eT (-(om * k)) (s * Pk a r s) *
    eT (om * (j - k)) (Real.sqrt n) * eT (om * (k - j)) (Z0 a C M N r s * 2 ^ ℓ)

-- `quintDual_sep` is stated and proved in `Thm102SepMain.lean`.

end Thm102S

end Goldbach1745928.V7.Spectral
