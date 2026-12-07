import Goldbach1745928.V7.Lichtman.Prop52Statement

/-!
# Lichtman, Lemma 5.1 (well-factorable exponential sum estimate) and Lemma 4.4

Statements used in the proof of Proposition 5.2 (`LichtmanProp52`).
Reading of the paper's `W` (arXiv:2309.08522v1, Lemma 5.1):
`W = sup_a ∑_{Q≤q≤Q', (q,a)=1} ∑_{r₁,r₂∼R} ∑_{s₁,s₂∼S} γ_{r₁}λ_{s₁}γ̄_{r₂}λ̄_{s₂}/(r₁r₂s₁s₂q)
  ∑_{n₁,n₂∼N} α_{n₁}ᾱ_{n₂} ∑_{1≤|h|≤H'} e(ah(n₁-n₂)·\overline{n₂r₁s₁dq}/(n₁r₂s₂))`
with the side conditions `(r₁s₁, ar₂s₂) = 1`, `(r₂s₂, aqdr₁s₁) = 1`, `r₁s₁ ≤ B₁`,
`r₂s₂ ≤ B₂`, `n₁ ≡ n₂ (mod qd)`, `(n₁, n₂qdr₁s₁) = 1`, `(n₂, n₁qdr₂s₂) = 1`,
`(n₁r₂s₂, n₂) ∈ 𝒩`, `|n₁ - n₂| ≥ N/(log x)^{C'}`.
The paper's `H' ≤ x^{o(1)} QR²S²/M` is formalised as `H' ≤ x^{ε/100} QR²S²/M`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `e(t) = exp(2πit)`. -/
def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- A representative in `[0, m)` of the inverse of `b` modulo `m` (`0` if not invertible). -/
def invMod (b m : ℕ) : ℕ := ((b : ZMod m)⁻¹ : ZMod m).val

/-- Lichtman's set `𝒩`: `(a,b), (a',b') ∈ 𝒩 → gcd(a,b') = gcd(a',b) = 1`. -/
def CrossCoprime (𝒩 : Set (ℕ × ℕ)) : Prop :=
  ∀ p ∈ 𝒩, ∀ p' ∈ 𝒩, Nat.Coprime p.1 p'.2 ∧ Nat.Coprime p'.1 p.2

/-- Nonzero integers `h` with `|h| ≤ H`. -/
def hRange (H : ℝ) : Finset ℤ :=
  (Finset.Icc (-(⌊H⌋₊ : ℤ)) (⌊H⌋₊ : ℤ)).filter (· ≠ 0)

/-- Inner `n₁, n₂, h` sum of `W` for fixed `q, r₁, r₂, s₁, s₂`. -/
def lemma51Inner (α : ℕ → ℂ) (a : ℤ) (d q r₁ r₂ s₁ s₂ : ℕ) (N H' Cl x : ℝ)
    (𝒩 : Set (ℕ × ℕ)) : ℂ :=
  ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
    if n₁ ≡ n₂ [MOD q * d] ∧ n₁.Coprime (n₂ * q * d * r₁ * s₁) ∧
        n₂.Coprime (n₁ * q * d * r₂ * s₂) ∧ (n₁ * r₂ * s₂, n₂) ∈ 𝒩 ∧
        N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂| then
      α n₁ * (starRingEnd ℂ) (α n₂) *
        ∑ h ∈ hRange H',
          eC ((a : ℝ) * h * ((n₁ : ℝ) - n₂) * invMod (n₂ * r₁ * s₁ * d * q) (n₁ * r₂ * s₂) /
            (n₁ * r₂ * s₂ : ℕ))
    else 0

/-- Lichtman's `W` in Lemma 5.1, for a fixed residue `a` and fixed `d`. -/
def lemma51W (α γ lam : ℕ → ℂ) (a : ℤ) (d : ℕ) (N Q Q' R S H' B₁ B₂ Cl x : ℝ)
    (𝒩 : Set (ℕ × ℕ)) : ℂ :=
  ∑ q ∈ (Finset.Icc ⌈Q⌉₊ ⌊Q'⌋₊).filter (fun q => q.Coprime a.natAbs),
  ∑ r₁ ∈ dyadic R, ∑ r₂ ∈ dyadic R, ∑ s₁ ∈ dyadic S, ∑ s₂ ∈ dyadic S,
    if (r₁ * s₁).Coprime (a.natAbs * r₂ * s₂) ∧
        (r₂ * s₂).Coprime (a.natAbs * q * d * r₁ * s₁) ∧
        ((r₁ * s₁ : ℕ) : ℝ) ≤ B₁ ∧ ((r₂ * s₂ : ℕ) : ℝ) ≤ B₂ then
      γ r₁ * lam s₁ * (starRingEnd ℂ) (γ r₂) * (starRingEnd ℂ) (lam s₂) /
          ((r₁ * r₂ * s₁ * s₂ * q : ℕ) : ℂ) *
        lemma51Inner α a d q r₁ r₂ s₁ s₂ N H' Cl x 𝒩
    else 0

/-- **Lichtman, Lemma 5.1.** For small `ε`, `NM ≍ x`, `Q < Nx^{-ε}`, `Q' ≤ 2Q`,
`H' ≤ x^{ε/100}QR²S²/M` and
`N²R²S < x^{1-7ε}`, `|a|^θ NR²S⁵Q < x^{2-14ε}`, `(NR/S)^{2θ} NR²S⁵Q < x^{2-14ε}`,
one has `|W| ≪ N²/(Qx^ε)` uniformly in `0 < |a| < x^{1+ε}`, `d ≥ 1` with `(d,a) = 1`,
`B₁, B₂`, the set `𝒩` and 1-bounded `α, γ, λ`. -/
def LichtmanLemma51 : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∀ Cl : ℝ,
  ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
  ∀ N M Q Q' R S H' B₁ B₂ : ℝ, 1 ≤ N → 1 ≤ M → 1 / 2 ≤ Q → 1 ≤ R → 1 ≤ S →
    x ≤ c₀ * (N * M) → N * M ≤ c₀ * x →
    Q < N / x ^ ε → Q' ≤ 2 * Q → H' ≤ x ^ (ε / 100) * Q * R ^ 2 * S ^ 2 / M →
    N ^ 2 * R ^ 2 * S < x ^ (1 - 7 * ε) →
  ∀ a : ℤ, a ≠ 0 → (|(a : ℝ)|) < x ^ (1 + ε) →
    (|(a : ℝ)|) ^ lichtmanTheta * N * R ^ 2 * S ^ 5 * Q < x ^ (2 - 14 * ε) →
    (N * R / S) ^ (2 * lichtmanTheta) * N * R ^ 2 * S ^ 5 * Q < x ^ (2 - 14 * ε) →
  ∀ d : ℕ, 1 ≤ d → d.Coprime a.natAbs →
  ∀ 𝒩 : Set (ℕ × ℕ), CrossCoprime 𝒩 →
  ∀ α γ lam : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → (∀ n, ‖lam n‖ ≤ 1) →
    ‖lemma51W α γ lam a d N Q Q' R S H' B₁ B₂ Cl x 𝒩‖ ≤ K * N ^ 2 / (Q * x ^ ε)

/-- The `z`-smooth part `sm(n; z) = ∏_{p ≤ z} p^{v_p(n)}`. -/
def smoothPart (n : ℕ) (z : ℝ) : ℕ :=
  (n.factorization.support.filter (fun p : ℕ => (p : ℝ) ≤ z)).prod
    (fun p : ℕ => p ^ n.factorization p)

/-- **Lichtman, Lemma 4.4** (= Maynard [29, Lemma 10.11]): moduli with large smooth part
contribute negligibly. Here `z₀ = x^{1/(log log x)^3}`, `y₀ = x^{1/log log x}`,
`|γ_b| ≤ τ(b)^B`, `Q < x^{1-ε}`. -/
def LichtmanLemma44 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A B : ℝ, 0 < A → 0 < B →
  ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ Q : ℝ, 1 ≤ Q → Q < x ^ (1 - ε) →
  ∀ γ : ℕ → ℂ, (∀ b, ‖γ b‖ ≤ ((b.divisors.card : ℝ)) ^ B) →
    ∑ q ∈ (dyadic Q).filter
        (fun q => x ^ (1 / Real.log (Real.log x)) < (smoothPart q (z0 x) : ℝ)),
      ⨆ c : {c : ℤ // IsCoprime c (q : ℤ)},
        ‖∑ b ∈ Finset.Icc 1 ⌊x⌋₊, γ b *
          ((if (b : ℤ) ≡ c.1 [ZMOD (q : ℤ)] then 1 else 0) -
            (if b.Coprime q then 1 else 0) / (q.totient : ℂ))‖
      ≤ K * x / Real.log x ^ A

end

end Goldbach1745928.V7.Lichtman
