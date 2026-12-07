import Goldbach1745928.V7.Spectral.ExceptionalTest

/-!
# Exceptional spectrum: bilinear forms of the Kuznetsov spectral terms (owner: spec2)

`∑_{m,n∼N} conj(a_m) a_n (term at (m,n))` for the Maass, holomorphic and Eisenstein
summands of `KuznetsovIdentity` (the `S(m,n)` formula with `σa = σb = σ`).
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- `∑_n a_n f(n)` over `n ∼ N`. -/
def linF (N : ℝ) (a : ℕ → ℂ) (f : ℕ → ℂ) : ℂ := ∑ n ∈ dyadic N, a n * f n

lemma bilin_eq (N : ℝ) (a f : ℕ → ℂ) (X : ℂ) :
    ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * (conj (f m) * f n * X) =
      ((‖linF N a f‖ ^ 2 : ℝ) : ℂ) * X := by
  have : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * (conj (f m) * f n * X) =
      conj (linF N a f) * linF N a f * X := by
    unfold linF
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul]; ring
  rw [this, Complex.conj_mul']; push_cast; ring

/-- Holomorphic Fourier coefficient normalized by `n^{-(k-1)/2}`. -/
def holoCoef {q : ℕ} (D : SpectralData q) (σ : SL2R) (p : Σ k : ℕ, Fin (D.holoDim k))
    (n : ℕ) : ℂ :=
  (((Real.sqrt n ^ (p.1 - 1))⁻¹ : ℝ) : ℂ) * D.ψ p.1 p.2 σ n

/-- The holomorphic weight `i^k (k-1)!/(4π)^{k-1} φ̃(k-1)` (zero unless `k` even, `≥ 2`). -/
def holoWeight {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (φ : ℝ → ℂ)
    (p : Σ k : ℕ, Fin (D.holoDim k)) : ℂ :=
  if Even p.1 ∧ 2 ≤ p.1 then
    Complex.I ^ p.1 * ((p.1 - 1).factorial : ℂ) / (((4 * Real.pi) ^ (p.1 - 1) : ℝ) : ℂ) *
      T.tilde φ (p.1 - 1)
  else 0

lemma holoTerm_eq {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R) (m n : ℕ)
    (φ : ℝ → ℂ) (p : Σ k : ℕ, Fin (D.holoDim k)) :
    holoTerm D T σ σ m n φ p =
      conj (holoCoef D σ p m) * holoCoef D σ p n * holoWeight D T φ p := by
  unfold holoTerm holoWeight holoCoef
  split_ifs with h
  · rw [map_mul, Complex.conj_ofReal]
    rw [Real.sqrt_mul (Nat.cast_nonneg m)]
    have h4 : (4 * Real.pi * (Real.sqrt m * Real.sqrt n)) ^ (p.1 - 1) =
        (4 * Real.pi) ^ (p.1 - 1) * Real.sqrt m ^ (p.1 - 1) * Real.sqrt n ^ (p.1 - 1) := by
      rw [mul_pow, mul_pow]; ring
    rw [← Complex.ofReal_pow, h4]
    by_cases hm : Real.sqrt m ^ (p.1 - 1) = 0
    · simp [hm]
    by_cases hn : Real.sqrt n ^ (p.1 - 1) = 0
    · simp [hn]
    have hpi : (4 * Real.pi) ^ (p.1 - 1) ≠ 0 := by positivity
    push_cast
    field_simp
  · simp

lemma maassTermPlus_eq {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R)
    (m n : ℕ) (φ : ℝ → ℂ) (j : D.MaassIdx) :
    maassTermPlus D T σ σ m n φ j =
      conj (D.ρ j σ m) * D.ρ j σ n * (T.hat φ (D.κ j) / Complex.cosh (Real.pi * D.κ j)) := by
  unfold maassTermPlus; ring

lemma eisTermPlus_eq {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R)
    (m n : ℕ) (φ : ℝ → ℂ) (c : D.CuspIdx) (r : ℝ) :
    eisTermPlus D T σ σ m n φ c r =
      conj (D.eis c σ m r) * D.eis c σ n r * T.hat φ r := by
  unfold eisTermPlus; ring

end Goldbach1745928.V7.Spectral
