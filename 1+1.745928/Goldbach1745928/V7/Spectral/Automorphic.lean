import Mathlib

/-!
# Automorphic forms for `Γ₀(M)`: definitions only (owner: yuju)

Concrete definitions needed to state the finite-place Kim–Sarnak bound faithfully and to
tie the spectral data of `Statements.lean` to actual automorphic forms, so that Hecke /
Atkin–Lehner theory, in particular Lichtman Lemma 9.6 (= ABL Lemma 3.2), can be *proved*
in `Hecke.lean` (owner: abl).  No theorems here.

Conventions (Iwaniec, *Spectral methods*, §8.5; Iwaniec–Kowalski §14.6):
* `affineMap a b d z = (a z + b)/d`.
* Normalized Hecke operator of weight `k` and level `M`:
  `T_n f(z) = n^{(k-1)/2} ∑_{ad = n, (a,M)=1} ∑_{0 ≤ b < d} d^{-k} f((az+b)/d)`.
  For `k = 0` this is `n^{-1/2} ∑_{ad=n} ∑_b f((az+b)/d)`; in weight `k` it is
  `n^{-(k-1)/2}` times the classical `T_n`.  With this normalization Ramanujan reads
  `|λ(p)| ≤ 2` and Kim–Sarnak reads `|λ(p)| ≤ p^{7/64} + p^{-7/64}`.
  For `p ∣ M` the operator `T_p` is the normalized `U_p`.
* `Δ = -y² (∂ₓ² + ∂ᵧ²)`; a Maass form with parameter `κ` has `Δ u = (1/4 + κ²) u`.
* Newform: Hecke eigenform for all `T_n` (`n ≥ 1`, level-`M` operators), whose
  eigenvalue system on `(n, M) = 1` occurs on no nonzero cusp form (same weight /
  Laplace eigenvalue) of a level `M' ∣ M`, `M' < M`.  By Atkin–Lehner theory (strong
  multiplicity one) this is equivalent to the usual definition (Hecke eigenform orthogonal
  to the oldforms); we use it because it needs no Petersson inner product.
-/

noncomputable section

open Complex UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

namespace Goldbach1745928.V7.Spectral

/-- `(a z + b)/d` on `ℍ` (for `a, d ≥ 1`; the identity otherwise). -/
def affineMap (a b d : ℕ) (z : ℍ) : ℍ :=
  if h : 0 < a ∧ 0 < d then
    ⟨((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ), by
      have hz : 0 < (z : ℂ).im := z.im_pos
      have ha : (0 : ℝ) < a := by exact_mod_cast h.1
      have hd : (0 : ℝ) < d := by exact_mod_cast h.2
      rw [Complex.div_natCast_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        zero_mul, add_zero]
      have : (0 : ℝ) < a * (z : ℂ).im := mul_pos ha hz
      positivity⟩
  else z

/-- Normalized weight-`k`, level-`M` Hecke operator
`T_n f(z) = n^{(k-1)/2} ∑_{ad=n, (a,M)=1} ∑_{0≤b<d} d^{-k} f((az+b)/d)`. -/
def heckeOp (k : ℤ) (M n : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
    ∑ a ∈ n.divisors.filter (fun a => Nat.Coprime a M),
      ∑ b ∈ Finset.range (n / a),
        ((((n / a : ℕ) : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * f (affineMap a b (n / a) z)

/-- `f` is an eigenfunction of all `T_n`, `n ≥ 1`, with eigenvalues `ev n`. -/
def IsHeckeEigen (k : ℤ) (M : ℕ) (f : ℍ → ℂ) (ev : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → heckeOp k M n f = ev n • f

/-- Hyperbolic Laplacian `Δ F(z) = -y² (∂ₓ² F + ∂ᵧ² F)` of `F : ℂ → ℂ` at `z = x + iy`. -/
def laplacian (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(((z.im : ℝ) : ℂ) ^ 2) *
    (iteratedFDeriv ℝ 2 F z ![1, 1] + iteratedFDeriv ℝ 2 F z ![Complex.I, Complex.I])

/-- The point `x + iy ∈ ℍ`. -/
def hpt (x y : ℝ) (hy : 0 < y) : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩

/-- Maass cusp form of weight 0, level `M`, spectral parameter `κ` (`Δ = 1/4 + κ²`):
smooth, `Γ₀(M)`-invariant, Laplace eigenfunction, bounded, with vanishing constant term
at every cusp (`∫_0^M f(γ(x+iy)) dx = 0` for every `γ ∈ SL₂(ℤ)`; `M` is a multiple of
every cusp width). -/
structure IsMaassCuspForm (M : ℕ) (κ : ℂ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (↑ₕ f) {z : ℂ | 0 < z.im}
  invariant : ∀ γ ∈ CongruenceSubgroup.Gamma0 M, ∀ z : ℍ, f (γ • z) = f z
  eigen : ∀ z : ℂ, 0 < z.im → laplacian (↑ₕ f) z = (1 / 4 + κ ^ 2) * (↑ₕ f) z
  bounded : ∃ B : ℝ, ∀ z, ‖f z‖ ≤ B
  cuspidal : ∀ γ : SL(2, ℤ), ∀ (y : ℝ) (hy : 0 < y),
    ∫ x in (0 : ℝ)..(M : ℝ), f (γ • hpt x y hy) = 0

/-- Hecke–Maass newform of level `M ≥ 1`, parameter `κ`, normalized Hecke eigenvalues
`ev n = λ_f(n)` (all `n ≥ 1`). -/
structure IsMaassNewform (M : ℕ) (κ : ℂ) (f : ℍ → ℂ) (ev : ℕ → ℂ) : Prop where
  level_pos : 1 ≤ M
  cusp : IsMaassCuspForm M κ f
  ne_zero : f ≠ 0
  hecke : IsHeckeEigen 0 M f ev
  new : ∀ M' : ℕ, M' ∣ M → M' < M → ∀ g : ℍ → ℂ, IsMaassCuspForm M' κ g →
    (∀ n : ℕ, 1 ≤ n → Nat.Coprime n M → heckeOp 0 M' n g = ev n • g) → g = 0

/-- Holomorphic cusp form of weight `k` for `Γ₀(M)` (Mathlib's `CuspForm`). -/
def IsHoloCuspForm (M : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∃ F : CuspForm ((CongruenceSubgroup.Gamma0 M : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)) k, ⇑F = f

/-- Holomorphic newform of weight `k`, level `M ≥ 1`, normalized eigenvalues `ev`. -/
structure IsHoloNewform (M : ℕ) (k : ℤ) (f : ℍ → ℂ) (ev : ℕ → ℂ) : Prop where
  level_pos : 1 ≤ M
  cusp : IsHoloCuspForm M k f
  ne_zero : f ≠ 0
  hecke : IsHeckeEigen k M f ev
  new : ∀ M' : ℕ, M' ∣ M → M' < M → ∀ g : ℍ → ℂ, IsHoloCuspForm M' k g →
    (∀ n : ℕ, 1 ≤ n → Nat.Coprime n M → heckeOp k M' n g = ev n • g) → g = 0

/-- `K_ν(y) = ∫_0^∞ e^{-y cosh t} cosh(νt) dt` (`y > 0`). -/
def besselK (ν : ℂ) (y : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-y * Real.cosh t) : ℝ) : ℂ) * Complex.cosh (ν * t)

end Goldbach1745928.V7.Spectral
