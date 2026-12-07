import Goldbach1745928.V7.Sieve.Profiles
import MathlibNt.SieveTheory.LinearSieve.UpperRosserDensity
import MathlibNt.SieveTheory.LinearSieve.FiniteWeights
import MathlibNt.SieveTheory.Switching.SuzukiPrimeSums
import AnalyticNumberTheory.Sieve.LinearSieve

/-!
# V7 §3: the Rosser–Iwaniec linear sieve for all `s` (published statements)

The literal cubic Rosser weights of goldbach-lean (`upperRosserWeight`,
`lowerRosserWeight`: `p₁⋯p_{m-1} p_m^3 < D` at odd/even positions) at natural
level `⌊Δ⌋ + 1`, for a dimension-one bounding sieve whose primes lie below `z`,
with `s = log Δ / log z`.  The main term is compared with the (unnormalized)
Jurkat–Richert functions `F = jr1965F`, `f = jr1965f` (`F(s) = 2e^γ/s` on
`[1,3]`, `f = 0` on `s ≤ 2`); V7's normalized `𝓕 = vF = F/(2e^γ)`, `𝔣 = vf`.

Uniformity: the threshold `z₀` depends only on `K, ρ, s₁`, not on the sieve.
Upper: `1 < s ≤ s₁`.  Lower: `2 ≤ s ≤ s₁` (for `s < 2`, `f = 0`; V7 uses the
trivial lower bound there).  Iwaniec 1980; Friedlander–Iwaniec, *Opera de
Cribro* ch. 11–12; proof via Suzuki's all-depth Lemma 14.4 in goldbach-lean.

The sieve inequalities themselves (`upperRosserWeight_certificate`,
`lowerRosserWeight_certificate`) and the support of the weights (the cube
tests, `upperRosserWeight_hasUpperLevelSupport`, ...) are in goldbach-lean.
-/

noncomputable section

namespace Goldbach1745928.V7.Sieve

open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

/-- Upper Rosser–Iwaniec linear sieve, main term, all `s > 1`. -/
def RosserIwaniecUpper : Prop :=
  ∀ K ρ s₁ : ℝ, 1 < K → 0 < ρ →
    ∃ z₀ : ℝ, ∀ (S : BoundingSieve) (z Δ s : ℝ),
      z₀ ≤ z → 2 ≤ z → 0 < Δ →
      HasDimensionOneLocalProductBound S K →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z) →
      s = Real.log Δ / Real.log z → 1 < s → s ≤ s₁ →
      S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes (Nat.floor Δ + 1)) ≤
        (jr1965F s + ρ) * AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S

/-- Lower Rosser–Iwaniec linear sieve, main term, all `s ≥ 2`. -/
def RosserIwaniecLower : Prop :=
  ∀ K ρ s₁ : ℝ, 1 < K → 0 < ρ →
    ∃ z₀ : ℝ, ∀ (S : BoundingSieve) (z Δ s : ℝ),
      z₀ ≤ z → 2 ≤ z → 0 < Δ →
      HasDimensionOneLocalProductBound S K →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z) →
      s = Real.log Δ / Real.log z → 2 ≤ s → s ≤ s₁ →
      (jr1965f s - ρ) * AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S ≤
        S.mainSum (LinearSieve.lowerRosserWeight S.prodPrimes (Nat.floor Δ + 1))

end Goldbach1745928.V7.Sieve
