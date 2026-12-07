import Goldbach1745928.V7.Lichtman.Lemma51CS

/-!
# Lemma 5.1, general outer form (request of sinb2, for Lemma 4.6)

`W` with arbitrary outer weights `w(q,r₁,r₂,s₂,n₁,n₂)` and an `h`-weight `η` in the inner sum.
This is what the proof of Lemma 5.1 actually bounds (all outer variables are estimated
trivially after Cauchy–Schwarz). The `B₁`-cut is not included (consumers do it themselves).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `I_η(f,b,c) = ∑_{s₁∼S, (s₁,ac)=1} λ_{s₁} ∑_{1≤|h|≤H'} η_h e(ahf\overline{bs₁}/c)`. -/
def lemma51Ieta (l : ℕ → ℂ) (η : ℤ → ℂ) (a f : ℤ) (b c : ℕ) (S H' : ℝ) : ℂ :=
  ∑ s₁ ∈ (dyadic S).filter (fun s => s.Coprime (a.natAbs * c)),
    l s₁ * ∑ h ∈ hRange H', η h * eC ((a : ℝ) * h * f * invMod (b * s₁) c / (c : ℕ))

/-- The general outer sum `∑_o w(o) I_η(f, n₂r₁, n₁r₂s₂)`. -/
def lemma51Outer (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℂ) (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (d : ℕ)
    (N Q Q' R S H' : ℝ) : ℂ :=
  ∑ o ∈ oBox a N Q Q' R S, w o *
    lemma51Ieta l η a (fOf d o.1 o.2.2.2.2.1 o.2.2.2.2.2) (o.2.2.2.2.2 * o.2.1)
      (o.2.2.2.2.1 * o.2.2.1 * o.2.2.2.1) S H'

/-- **Lemma 5.1, general outer form.** Same scales and quantifiers as `LichtmanLemma51` except `1/2 ≤ R` (sinb2 request);
the coefficients are an outer weight `w` with `|w(o)| ≤ 1/(q r₁ r₂ s₂ S)` supported on the
outer conditions `outerO`, and 1-bounded `λ`, `η`. -/
def LichtmanLemma51O : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∀ Cl : ℝ,
  ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
  ∀ N M Q Q' R S H' B₂ : ℝ, 1 ≤ N → 1 ≤ M → 1 / 2 ≤ Q → 1 / 2 ≤ R → 1 ≤ S →
    x ≤ c₀ * (N * M) → N * M ≤ c₀ * x →
    Q < N / x ^ ε → Q' ≤ 2 * Q → H' ≤ x ^ (ε / 100) * Q * R ^ 2 * S ^ 2 / M →
    N ^ 2 * R ^ 2 * S < x ^ (1 - 7 * ε) →
  ∀ a : ℤ, a ≠ 0 → (|(a : ℝ)|) < x ^ (1 + ε) →
    (|(a : ℝ)|) ^ lichtmanTheta * N * R ^ 2 * S ^ 5 * Q < x ^ (2 - 14 * ε) →
    (N * R / S) ^ (2 * lichtmanTheta) * N * R ^ 2 * S ^ 5 * Q < x ^ (2 - 14 * ε) →
  ∀ d : ℕ, 1 ≤ d → d.Coprime a.natAbs →
  ∀ 𝒩 : Set (ℕ × ℕ), CrossCoprime 𝒩 →
  ∀ (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℂ) (l : ℕ → ℂ) (η : ℤ → ℂ),
    (∀ o, ‖w o‖ ≤ 1 / (((o.1 * o.2.1 * o.2.2.1 * o.2.2.2.1 : ℕ) : ℝ) * S)) →
    (∀ o, w o ≠ 0 → outerO a d N B₂ Cl x 𝒩 o) →
    (∀ s, ‖l s‖ ≤ 1) → (∀ h, ‖η h‖ ≤ 1) →
    ‖lemma51Outer w l η a d N Q Q' R S H'‖ ≤ K * N ^ 2 / (Q * x ^ ε)

end

end Goldbach1745928.V7.Lichtman
