import Mathlib

/-!
# Lichtman, Proposition 5.2 (statement)

Lichtman, *Primes in arithmetic progressions to large moduli, and Goldbach beyond the
square-root barrier*, arXiv:2309.08522v1, Proposition 5.2 ("Well-factorable estimate for
convolutions"), in the form used by V7 §3.1, equations `(distribution-input)` and `(aux-sw)`.

Dictionary (Lichtman → V7): `N ↦ U`, `M ↦ V`, `Q₁,Q₂,Q₃` unchanged, `θ = 7/32`
(Lichtman's normalisation of the Ramanujan–Petersson exponent, footnotes 2 and 4 of the
paper; this is the Kim–Sarnak bound in the Deshouillers–Iwaniec normalisation).

Quantifier structure (how the `≪` of the paper is read):
* `ε` is any sufficiently small positive constant (`0 < ε < ε₀`); V7 only uses `ε ≪ δ`.
* `NM ≍ x` is read with a fixed implied constant `c₀ ≥ 1`.
* The Siegel–Walfisz condition (Definition 2.1) is used with fixed data `(B, K)`:
  the exponent `B` in `τ(d)^{O(1)}` and the implied constants `K A`.
* The implied constant of the conclusion may depend on `ε, c₀, B, K, A`, and the estimate is
  claimed for all sufficiently large `x`, uniformly in `N, M, Q₁, Q₂, Q₃`, in `a` with
  `0 < |a| < x^{1+ε/4}` and in the coefficient sequences.
* `sup_a` in the paper is read as "for every such `a`, with a bound independent of `a`";
  the modulus coefficients may depend on `a` (they must be supported on `(qᵢ, a) = 1`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

/-- The exponent `θ = 7/32` towards Ramanujan–Petersson in Lichtman's normalisation. -/
def lichtmanTheta : ℝ := 7 / 32

/-- The dyadic range `n ∼ N`, i.e. `N < n ≤ 2N`, as a finset of natural numbers. -/
def dyadic (N : ℝ) : Finset ℕ := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊

theorem mem_dyadic {N : ℝ} (hN : 0 ≤ N) {n : ℕ} :
    n ∈ dyadic N ↔ N < n ∧ (n : ℝ) ≤ 2 * N := by
  unfold dyadic
  rw [Finset.mem_Ioc, Nat.floor_lt hN, Nat.le_floor_iff (by linarith)]

/-- All prime factors of `n` exceed `z` (Lichtman: `P⁻(n) > z`, with `P⁻(1) = +∞`). -/
def AllPrimeFactorsGt (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z < p

/-- The rough cutoff `z₀ = x^{1/(log log x)^3}`. This is definitionally equal (`rfl`) to
`Goldbach1745928.HeathBrown.lichtmanRoughCutoff` in `Goldbach1745928/PrimeSlotSW.lean`; it is
restated here so that the statement module imports only Mathlib. -/
def z0 (x : ℝ) : ℝ := x ^ (1 / (Real.log (Real.log x)) ^ 3)

/-- Lichtman, Definition 2.1 / V7 `(aux-sw)`: the Siegel–Walfisz condition at scale `N`,
with divisor exponent `B` and implied constants `K A`. For every `A > 1`, `d, q ≥ 1` and
`(c, q) = 1`,
`|∑_{n∼N, n≡c (q), (n,d)=1} αₙ - φ(q)⁻¹ ∑_{n∼N, (n,dq)=1} αₙ| ≤ K(A) N τ(d)^B (log N)^{-A}`. -/
def SiegelWalfiszAt (α : ℕ → ℂ) (N : ℝ) (B : ℕ) (K : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ d q c : ℕ, 1 ≤ d → 1 ≤ q → c.Coprime q →
    ‖(∑ n ∈ dyadic N with (n ≡ c [MOD q] ∧ n.Coprime d), α n) -
        (1 / (q.totient : ℂ)) * ∑ n ∈ dyadic N with n.Coprime (d * q), α n‖ ≤
      K A * N * (d.divisors.card : ℝ) ^ B / Real.log N ^ A

/-- Lichtman's `Δ(q) = ∑_{n∼N} ∑_{m∼M} αₙ βₘ (1_{nm ≡ a (q)} - 1_{(nm,q)=1}/φ(q))`. -/
def lichtmanDelta (α β : ℕ → ℂ) (N M : ℝ) (a : ℤ) (q : ℕ) : ℂ :=
  ∑ n ∈ dyadic N, ∑ m ∈ dyadic M, α n * β m *
    ((if ((n * m : ℕ) : ℤ) ≡ a [ZMOD (q : ℤ)] then 1 else 0) -
      (if (n * m).Coprime q then 1 else 0) / (q.totient : ℂ))

/-- The four scale inequalities of Proposition 5.2, in Lichtman's form
(V7 `(distribution-input)` with `N = U`):
`Q₁ < N x^{-ε}`, `N² Q₂ Q₃² < x^{1-8ε}`, `|a|^θ N Q₁ Q₂⁵ Q₃² < x^{2-15ε}`,
`(N Q₃/Q₂)^{2θ} N Q₁ Q₂⁵ Q₃² < x^{2-15ε}`. -/
structure Prop52Scales (ε x N Q₁ Q₂ Q₃ : ℝ) (a : ℤ) : Prop where
  q1 : Q₁ < N / x ^ ε
  q23 : N ^ 2 * Q₂ * Q₃ ^ 2 < x ^ (1 - 8 * ε)
  resid : (|(a : ℝ)|) ^ lichtmanTheta * N * Q₁ * Q₂ ^ 5 * Q₃ ^ 2 < x ^ (2 - 15 * ε)
  spec : (N * Q₃ / Q₂) ^ (2 * lichtmanTheta) * N * Q₁ * Q₂ ^ 5 * Q₃ ^ 2 < x ^ (2 - 15 * ε)

/-- The weighted sum `∑_{q₁∼Q₁} ∑_{q₂∼Q₂} ∑_{q₃∼Q₃} γ_{q₁} λ_{q₂} ν_{q₃} Δ(q₁q₂q₃)`. -/
def prop52Sum (α β γ lam ν : ℕ → ℂ) (N M Q₁ Q₂ Q₃ : ℝ) (a : ℤ) : ℂ :=
  ∑ q₁ ∈ dyadic Q₁, ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃,
    γ q₁ * lam q₂ * ν q₃ * lichtmanDelta α β N M a (q₁ * q₂ * q₃)

/-- **Lichtman, Proposition 5.2** in the form of V7 §3.1.

There is `ε₀ > 0` such that for every `0 < ε < ε₀`, every constant `c₀ ≥ 1` for `NM ≍ x`,
all Siegel–Walfisz data `(B, K)` and every `A > 0` there are `C, X₀` such that for `x ≥ X₀`,
all scales `N, M ≥ 1`, `Q₁, Q₂, Q₃ ≥ 1/2` (Lichtman's `q ∼ Q` is `Q ≤ q < 2Q`, so `q = 1`
must be allowed; `dyadic (1/2) = {1}`; change request sowon, wave 7) with `x ≤ c₀NM`, `NM ≤ c₀x` and the four inequalities,
every integer `0 < |a| < x^{1+ε/4}` (Lichtman: `x^{1+ε}`; restricted because Lichtman's
Lemma 4.6 drops a phase of size `|a|/x`, see notes/sinb2.md; V7 uses `a = N ≍ x`), and all 1-bounded `α, β, γ, λ, ν` with `α` supported on
`P⁻(n) > z₀` and satisfying `SiegelWalfiszAt α N B K`, and `γ, λ, ν` supported on integers
coprime to `a`, the weighted discrepancy is at most `C x (log x)^{-A}`. -/
def LichtmanProp52 : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∀ (B : ℕ) (K : ℝ → ℝ),
  ∀ A : ℝ, 0 < A →
  ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
  ∀ N M Q₁ Q₂ Q₃ : ℝ, 1 ≤ N → 1 ≤ M → 1 / 2 ≤ Q₁ → 1 / 2 ≤ Q₂ → 1 / 2 ≤ Q₃ →
    x ≤ c₀ * (N * M) → N * M ≤ c₀ * x →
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
    ‖prop52Sum α β γ lam ν N M Q₁ Q₂ Q₃ a‖ ≤ C * x / Real.log x ^ A

/-! ### Comparison with V7's displayed form of the fourth inequality -/

/-- Lichtman's fourth inequality `(NQ₃/Q₂)^{2θ} N Q₁ Q₂⁵ Q₃²` equals V7's
`U^{1+2θ} Q₁ Q₂^{5-2θ} Q₃^{2+2θ}` (with `U = N`). -/
theorem spec_term_eq_v7 {N Q₁ Q₂ Q₃ : ℝ} (hN : 0 < N) (hQ₂ : 0 < Q₂) (hQ₃ : 0 < Q₃)
    (t : ℝ) :
    (N * Q₃ / Q₂) ^ (2 * t) * N * Q₁ * Q₂ ^ 5 * Q₃ ^ 2 =
      N ^ (1 + 2 * t) * Q₁ * Q₂ ^ ((5 : ℝ) - 2 * t) * Q₃ ^ ((2 : ℝ) + 2 * t) := by
  rw [Real.div_rpow (by positivity) hQ₂.le, Real.mul_rpow hN.le hQ₃.le,
    Real.rpow_add hN, Real.rpow_sub hQ₂, Real.rpow_add hQ₃, Real.rpow_one]
  have h5 : Q₂ ^ (5 : ℝ) = Q₂ ^ (5 : ℕ) := by norm_cast
  have h2 : Q₃ ^ (2 : ℝ) = Q₃ ^ (2 : ℕ) := by norm_cast
  rw [h5, h2]
  have : 0 < Q₂ ^ (2 * t) := Real.rpow_pos_of_pos hQ₂ _
  field_simp

/-- V7's form of the scale conditions (`U = N`), equivalent to `Prop52Scales`. -/
theorem prop52Scales_iff_v7 {ε x N Q₁ Q₂ Q₃ : ℝ} {a : ℤ}
    (hN : 0 < N) (hQ₂ : 0 < Q₂) (hQ₃ : 0 < Q₃) :
    Prop52Scales ε x N Q₁ Q₂ Q₃ a ↔
      (Q₁ < N / x ^ ε ∧ N ^ 2 * Q₂ * Q₃ ^ 2 < x ^ (1 - 8 * ε) ∧
        (|(a : ℝ)|) ^ lichtmanTheta * N * Q₁ * Q₂ ^ 5 * Q₃ ^ 2 < x ^ (2 - 15 * ε) ∧
        N ^ (1 + 2 * lichtmanTheta) * Q₁ * Q₂ ^ ((5 : ℝ) - 2 * lichtmanTheta) *
          Q₃ ^ ((2 : ℝ) + 2 * lichtmanTheta) < x ^ (2 - 15 * ε)) := by
  rw [← spec_term_eq_v7 hN hQ₂ hQ₃]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩

end

end Goldbach1745928.V7.Lichtman
