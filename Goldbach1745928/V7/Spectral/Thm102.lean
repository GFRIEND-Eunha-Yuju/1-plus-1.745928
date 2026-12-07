import Goldbach1745928.V7.Spectral.Kloosterman

/-!
# Spectral layer: the statement of Lichtman Theorem 10.2 used here (owner: yuju)

Internal interface between the spectral bound (Lichtman §10, `lichtmanThm102_of_hyp`) and
the completion-of-sums step (`lichtmanThm18Q1_of_thm102`, DI Theorem 12 / Drappeau
Theorem 2.1 route).  Not consumed outside the spectral layer, so it is specialized to
exactly what the completion step produces (wave 6 restatement):

* the weight is the Poisson dual of a Theorem 1.8 weight `g`:
  `ǧ(c,m,n,r,s) = (sc)⁻¹ ∫ g(c,t,n,r,s) e(-sgn·m t/(sc)) dt` (frequency `h = sgn·m`);
* `n` ranges over `1 ≤ n ≤ N` with `b` as in Theorem 1.8 (`QuintSupport`), `r ∼ R`, `s ∼ S`;
* the `c`-sum runs over `(c, r) = 1` with **no** condition `(c, s) = 1`: Theorem 1.8 has
  `(rd, sc) = 1`, which allows `(c, s) > 1`, and the cusp pair `(∞, 1/s)` of `Γ₀(rs)` has
  moduli `γ = cs√r` for every `c` with `(c, r) = 1`.  Lichtman's (10.2) writes `(c, q₀s) = 1`
  (math issue 12: read as `(c, q₀r) = 1`);
* only `M ≤ (CS/D) X^{2ε₀}` (`X = |a|CDNRS`) is needed: larger frequencies are handled by
  the decay of `ǧ` in the completion step;
* the bound is Lichtman's `L₁ √M` times the size `D/(CS)` of `ǧ`, with loss
  `X^{ε + K₀ε₀}` (the derivative bounds of `ǧ` have exponent `1 - ε₀`, as in Theorem 1.8).
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

/-- The Poisson dual weight `ǧ(c,m,n,r,s) = (sc)⁻¹ ∫_ℝ g(c,t,n,r,s) e(-sgn·m t/(sc)) dt`. -/
def dualWeight (g : (Fin 5 → ℝ) → ℂ) (sgn : ℤ) (c m n r s : ℕ) : ℂ :=
  (1 / ((s : ℂ) * c)) *
    ∫ t : ℝ, g ![(c : ℝ), t, n, r, s] * eAdd (-((sgn : ℝ) * m * t) / ((s : ℝ) * c))

/-- The dual quintilinear sum (Lichtman (10.2) with `a_m = 1_{m∼M}`, `q₀ = 1`, `t = 0`):
`∑_{r∼R, s∼S, (r,s)=1} ∑_{m∼M} ∑_{1≤n≤N} b_{n,r,s} ∑_{c ≤ 2C, (c,r)=1}
   ǧ(c,m,n,r,s) S(m r̄, sgn·a n; sc)`. -/
def quintDual (sgn a : ℤ) (C M N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ)
    (g : (Fin 5 → ℝ) → ℂ) : ℂ :=
  ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
    ∑ m ∈ dyadic M, ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, b n r s *
      ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => Nat.Coprime c r),
        dualWeight g sgn c m n r s *
          kloosterman ((m * invMod r (s * c) : ℕ) : ℤ) (sgn * a * n) (s * c)

/-- `L₁²` of Lichtman Theorem 10.2 (`q₀ = 1`, `θ = 7/32`, `a` replaced by `|a|`). -/
def lichtmanL1sq (a : ℤ) (C M N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ) : ℝ :=
  let θ : ℝ := 7 / 32
  let A : ℝ := |(a : ℝ)| * M * N / (C ^ 2 * S)
  C ^ 4 * S ^ 3 * R / (|(a : ℝ)| * M * N + C ^ 2 * S ^ 2 * R) *
    (∑ n'' ∈ smoothDivisors a (2 * N), (|(a : ℝ)| * n'') ^ θ *
        (N / n'' + R * S + A) * (M + R * S + A) * bTildeNormSq b N R S n''
      + (C * S * Real.sqrt R) ^ (2 * θ) * (N + R * S) ^ (1 - θ) * (M + R * S) ^ (1 - 2 * θ) *
        bTildeNormSq b N R S 1)

/-- `b_{n,r,s}` is supported on `n > N/2` (with `QuintSupport N R S b`: `n ∈ (N/2, N]`,
Lichtman's `n ∼ N`). -/
def DyadicN (N : ℝ) (b : ℕ → ℕ → ℕ → ℂ) : Prop := ∀ n r s, b n r s ≠ 0 → N / 2 < (n : ℝ)

/-- **Lichtman Theorem 10.2** in the dual form used by the completion step.
Wave 10: `b` is supported on `n ∈ (N/2, N]` (`DyadicN`), as in Lichtman (`n ∼ N`).  The
version with `n ∈ [1, N]` and `L₁(N)` is not what Lichtman proves (`L₁` is not monotone in
`N`); Theorem 1.8 for general `b` follows from the dyadic case because `𝒥` is monotone
(`Compl.thm18Q1_of_dyadic`).
Wave 14: only `ε₀ ≤ 1/2` is required (the completion step uses the trivial bound for
`ε₀ > 1/2`). -/
def LichtmanThm102 : Prop :=
  ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ ε : ℝ, 0 < ε → ∀ ε0 : ℝ, 0 < ε0 → ∀ B : (Fin 5 → ℕ) → ℝ,
    ∃ K : ℝ, ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S → ε0 ≤ 1 / 2 →
    ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b → DyadicN N b →
    ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 B g → IsProdWeight g →
    ∀ a : ℤ, a ≠ 0 → QuintCoprime a b → ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) →
    ∀ M : ℝ, 1 / 2 ≤ M →
      M ≤ C * S / D * (|(a : ℝ)| * C * D * N * R * S) ^ (2 * ε0) →
      ‖quintDual sgn a C M N R S b g‖ ≤
        K * (|(a : ℝ)| * C * D * N * R * S) ^ (ε + K0 * ε0) * (D / (C * S)) *
          Real.sqrt (lichtmanL1sq a C M N R S b * M)

/-- Theorem 1.8 (`q₀ = 1`) for `b` supported on `n ∈ (N/2, N]`. -/
def LichtmanThm18Q1Dy : Prop :=
  ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ ε : ℝ, 0 < ε → ∀ ε0 : ℝ, 0 < ε0 → ∀ B : (Fin 5 → ℕ) → ℝ,
    ∃ Cst : ℝ, ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
    ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b → DyadicN N b →
    ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 B g → IsProdWeight g →
    ∀ a : ℤ, a ≠ 0 → QuintCoprime a b →
      ‖quintSum a 1 0 0 C D N R S b g‖ ≤
        Cst * (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (ε + K0 * ε0) *
          ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b)

namespace Compl

/-- The inner `d`-sum of `quintSum` with `q₀ = 1`. -/
def innerD (a : ℤ) (D : ℝ) (g : (Fin 5 → ℝ) → ℂ) (c n r s : ℕ) : ℂ :=
  ∑ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => Nat.Coprime (1 * r * d) (s * c)),
    g ![(c : ℝ), d, n, r, s] * eAdd ((a : ℝ) * n * (invMod (r * d) (s * c) : ℝ) / ((s : ℝ) * c))

/-- Zero frequency: `ǧ_0 S(0, an; sc)`. -/
def zeroC (a : ℤ) (g : (Fin 5 → ℝ) → ℂ) (c n r s : ℕ) : ℂ :=
  dualWeight g 0 c 0 n r s * kloosterman 0 (a * n) (s * c)

end Compl

end Goldbach1745928.V7.Spectral
