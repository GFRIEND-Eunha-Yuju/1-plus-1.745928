import Goldbach1745928.V7.Lichtman.Lemma51
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff

/-!
# Lichtman Prop 5.2 from Lemma 5.1: dispersion layer (statements)

Owner: sinb2. This file fixes the interfaces of the reduction
`LichtmanLemma44 → LichtmanLemma51 → LichtmanProp52A`
(Lichtman arXiv:2309.08522v1 §5, proof of Prop 5.2; Maynard I, Prop 13.4/Lemma 13.5,
Lemma 17.3; Maynard II, Prop 6.8, Lemmas 6.9–6.10).

Chain (see `Goldbach1745928/V7/Lichtman/DispersionChain.lean`):
* `prop52A_of_real`    : `Prop52AReal → LichtmanProp52A`   (real/imaginary splitting);
* `prop52AReal_of_core` : `LichtmanLemma44 → CoreBound → Prop52AReal`
  (rough/smooth split of `q₂, q₃`, Lemma 4.4 for large smooth parts, dyadic pieces);
* `coreBound_of_parts`  : `Prop45 → Lemma47 → E3Bound → CoreBound`.
* leaves: `Prop45` (dispersion, Maynard I Prop 13.4 with `E = 1`), `Lemma47`
  (Lichtman Lemma 4.7, Weil), `E3Bound` (Lichtman Lemma 4.6 + Lemma 5.1).

## Deviation from the published `LichtmanProp52` (math issue, see notes/sinb2.md)
Lichtman's proof of Lemma 4.6 replaces `e(ah\overline{n₁r₂}/(qr₁) + ah\overline{n₂qr₁}/r₂)` by
`e(ah\overline{n₂qr₁}(n₁-n₂)/(n₁r₂))`; the discarded phase `ah/(qr₁r₂n₁)` has size `≍ |a|/x`,
which is not small for `|a|` near `x^{1+ε}` (the error bound displayed in Lichtman's proof is off
by a factor `x`). Keeping the phase exactly costs a factor `|a| x^{o(1)}/x` in partial summation,
which Lemma 5.1's saving `x^{-ε}` absorbs only for `|a| ≤ x^{1+ε/4}` (enough for V7, which uses
`a = N ≍ x`). `LichtmanProp52A` is `LichtmanProp52` with `|a| < x^{1+ε/4}`.

Conventions: the moduli of the dispersion are `q · d · ρ` with `q ∼ Q` (outer, coefficient `γ`),
`d = e f` (`e ∼ E`, `f ∼ F`, the smooth parts of `q₂, q₃`, `EF ≤ x^{ε/1000}`) and `ρ = s r`
(`s ∼ S`, `r ∼ R` the rough parts of `q₂, q₃`). Lemma 5.1's `(γ, λ, R, S)` are our
`(c' f ·, c e ·, R, S)`. Unlike Maynard, the outer `q`-sum is sharp (no `ψ₀(q/Q)`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real
open scoped FourierTransform

noncomputable section

open scoped Classical

/-- Maynard's fixed smooth weight `ψ₀`: `C^∞`, `0 ≤ ψ₀ ≤ 1`, `= 1` on `[1,2]`,
supported in `[1/2, 5/2]` (goldbach-lean's `dyadicCutoff`). -/
def psi0 (t : ℝ) : ℝ :=
  MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.dyadicCutoff t

/-- `ψ̂₀(ξ) = ∫ ψ₀(t) e(-ξt) dt` (Mathlib's `𝓕`). -/
def psiHat (ξ : ℝ) : ℂ :=
  (𝓕 MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.dyadicCutoffSchwartz) ξ

/-- `LichtmanProp52` with the residue range `|a| < x^{1+ε/4}` (see the module docstring). -/
def LichtmanProp52A : Prop :=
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

/-- `LichtmanProp52A` restricted to real coefficient sequences. -/
def Prop52AReal : Prop :=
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
  ∀ α β γ lam ν : ℕ → ℝ,
    (∀ n, |α n| ≤ 1) → (∀ m, |β m| ≤ 1) →
    (∀ q, |γ q| ≤ 1) → (∀ q, |lam q| ≤ 1) → (∀ q, |ν q| ≤ 1) →
    (∀ n, α n ≠ 0 → AllPrimeFactorsGt (z0 x) n) →
    SiegelWalfiszAt (fun n => (α n : ℂ)) N B K →
    (∀ q, γ q ≠ 0 → q.Coprime a.natAbs) →
    (∀ q, lam q ≠ 0 → q.Coprime a.natAbs) →
    (∀ q, ν q ≠ 0 → q.Coprime a.natAbs) →
    ‖prop52Sum (fun n => (α n : ℂ)) (fun n => (β n : ℂ)) (fun n => (γ n : ℂ))
        (fun n => (lam n : ℂ)) (fun n => (ν n : ℂ)) N M Q₁ Q₂ Q₃ a‖ ≤
      C * x / Real.log x ^ A

/-! ### The core sum after the rough/smooth split -/

/-- `∑_{q∼Q} ∑_{e∼E} ∑_{f∼F} ∑_{s∼S} ∑_{r∼R} γ_q c(e,s) c'(f,r) Δ(q·ef·sr)`. -/
def coreSum (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (N M Q E F S R : ℝ) (a : ℤ) : ℂ :=
  ∑ q ∈ dyadic Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ s ∈ dyadic S, ∑ r ∈ dyadic R,
    ((γ q * c e s * c' f r : ℝ) : ℂ) *
      lichtmanDelta (fun n => (α n : ℂ)) (fun n => (β n : ℂ)) N M a (q * (e * f) * (s * r))

/-- Scale hypotheses of the core estimate (Lichtman's conditions with room for the
`x^{o(1)}` losses of the split). -/
structure CoreScales (ε c₀ x N M Q E F S R : ℝ) (a : ℤ) : Prop where
  hN : 1 ≤ N
  hM : 1 ≤ M
  hQ : 1 / 2 ≤ Q
  hE : 1 / 2 ≤ E
  hF : 1 / 2 ≤ F
  hS : 1 / 2 ≤ S
  hR : 1 / 2 ≤ R
  hx₁ : x ≤ c₀ * (N * M)
  hx₂ : N * M ≤ c₀ * x
  hEF : E * F ≤ x ^ (ε / 1000)
  hQN : Q < N / x ^ ε
  h51a : N ^ 2 * R ^ 2 * S < x ^ (1 - 15 * ε / 2)
  ha₀ : a ≠ 0
  ha : (|(a : ℝ)|) < x ^ (1 + ε / 4)
  h51b : (|(a : ℝ)|) ^ lichtmanTheta * N * R ^ 2 * S ^ 5 * Q < x ^ (2 - 29 * ε / 2)
  h51c : (N * R / S) ^ (2 * lichtmanTheta) * N * R ^ 2 * S ^ 5 * Q < x ^ (2 - 29 * ε / 2)

/-- Coefficient hypotheses of the core estimate (all real, 1-bounded). -/
structure CoreCoeffs (x : ℝ) (a : ℤ) (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) : Prop where
  hα : ∀ n, |α n| ≤ 1
  hβ : ∀ m, |β m| ≤ 1
  hγ : ∀ q, |γ q| ≤ 1
  hc : ∀ e s, |c e s| ≤ 1
  hc' : ∀ f r, |c' f r| ≤ 1
  hαr : ∀ n, α n ≠ 0 → AllPrimeFactorsGt (z0 x) n
  hγa : ∀ q, γ q ≠ 0 → q.Coprime a.natAbs
  hcs : ∀ e s, c e s ≠ 0 → AllPrimeFactorsGt (z0 x) s ∧ (e * s).Coprime a.natAbs
  hc'r : ∀ f r, c' f r ≠ 0 → AllPrimeFactorsGt (z0 x) r ∧ (f * r).Coprime a.natAbs

/-- **Core estimate**: the dyadic piece of Prop 5.2 with small smooth part `d = ef`. -/
def CoreBound : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∀ (B : ℕ) (K : ℝ → ℝ),
  ∀ A : ℝ, 0 < A →
  ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    SiegelWalfiszAt (fun n => (α n : ℂ)) N B K →
    ‖coreSum α β γ c c' N M Q E F S R a‖ ≤ C * x / Real.log x ^ A

/-! ### The exponential sums `E₁`, `E₂` of the dispersion (Maynard I, Prop 13.4, `E = 1`) -/

/-- Truncation `H₁ = 32 x^{ε/1000} Q E F S R / M` (`≥ x^{ε/1000} qdρ/M`). -/
def dispH1 (ε x M Q E F S R : ℝ) : ℝ := 32 * x ^ (ε / 1000) * Q * E * F * S * R / M

/-- Truncation `H₂ = 128 x^{ε/1000} Q E F (S R)² / M` (`≥ x^{ε/1000} qdρ₁ρ₂/M`). -/
def dispH2 (ε x M Q E F S R : ℝ) : ℝ := 128 * x ^ (ε / 1000) * Q * E * F * (S * R) ^ 2 / M

/-- Maynard's `E₁` (sharp outer `q`):
`∑_{q∼Q,(q,a)=1} ∑_{e,f} ∑_{ρ₁=s₁r₁, ρ₂=s₂r₂} λ(ρ₁)λ(ρ₂)/(φ(qdρ₂) qdρ₁)
  ∑_{(n₁,qdρ₁)=1, (n₂,qdρ₂)=1} α_{n₁}α_{n₂} ∑_{1≤|h|≤H} ψ̂₀(hM/(qdρ₁)) e(ah\overline{n₁}/(qdρ₁))`. -/
def dispE1 (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R H : ℝ) : ℂ :=
  ∑ q ∈ (dyadic Q).filter (fun q => q.Coprime a.natAbs),
  ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
  ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
    ((c e s₁ * c' f r₁ * c e s₂ * c' f r₂ : ℝ) : ℂ) /
        (((q * (e * f) * (s₂ * r₂)).totient * (q * (e * f) * (s₁ * r₁)) : ℕ) : ℂ) *
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        if n₁.Coprime (q * (e * f) * (s₁ * r₁)) ∧ n₂.Coprime (q * (e * f) * (s₂ * r₂)) then
          ((α n₁ * α n₂ : ℝ) : ℂ) *
            ∑ h ∈ hRange H,
              psiHat ((h : ℝ) * M / ((q * (e * f) * (s₁ * r₁) : ℕ) : ℝ)) *
                eC ((a : ℝ) * h * (invMod n₁ (q * (e * f) * (s₁ * r₁)) : ℝ) /
                  ((q * (e * f) * (s₁ * r₁) : ℕ) : ℝ))
        else 0

/-- Maynard's `E₂` for one fixed smooth pair `(e, f)` (`d = ef`), with weight `1/(qρ₁ρ₂)`
(so `E₂ = ∑_{e,f} E₃(e,f)/(ef)`). -/
def dispE3 (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (e f : ℕ) (N M Q S R H Cl x : ℝ) : ℂ :=
  ∑ q ∈ (dyadic Q).filter (fun q => q.Coprime a.natAbs),
  ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
    if (s₁ * r₁).Coprime (a.natAbs * (s₂ * r₂)) ∧
        (s₂ * r₂).Coprime (a.natAbs * q * (e * f) * (s₁ * r₁)) then
      ((c e s₁ * c' f r₁ * c e s₂ * c' f r₂ : ℝ) : ℂ) /
          ((q * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℂ) *
        ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
          if n₁ ≡ n₂ [MOD q * (e * f)] ∧ n₁.Coprime (n₂ * q * (e * f) * (s₁ * r₁)) ∧
              n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂)) ∧
              N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂| then
            ((α n₁ * α n₂ : ℝ) : ℂ) *
              ∑ h ∈ hRange H,
                psiHat ((h : ℝ) * M / ((q * (e * f) * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ)) *
                  eC ((a : ℝ) * h * (invMod (n₁ * (s₂ * r₂)) (q * (e * f) * (s₁ * r₁)) : ℝ) /
                        ((q * (e * f) * (s₁ * r₁) : ℕ) : ℝ) +
                      (a : ℝ) * h * (invMod (n₂ * q * (e * f) * (s₁ * r₁)) (s₂ * r₂) : ℝ) /
                        ((s₂ * r₂ : ℕ) : ℝ))
          else 0
    else 0

/-- Maynard's `E₂ = ∑_{e∼E} ∑_{f∼F} E₃(e,f)/(ef)`. -/
def dispE2 (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R H Cl x : ℝ) : ℂ :=
  ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
    (1 / ((e * f : ℕ) : ℂ)) * dispE3 α c c' a e f N M Q S R H Cl x

/-! ### The three analytic leaves -/

/-- **Dispersion** (Lichtman Prop 4.5 = Maynard I Prop 13.4 with `E = 1`, specialised). -/
def Prop45 : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∀ (B : ℕ) (K : ℝ → ℝ),
  ∀ A : ℝ, 0 < A →
  ∃ Cl C K' X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    SiegelWalfiszAt (fun n => (α n : ℂ)) N B K →
    ‖coreSum α β γ c c' N M Q E F S R a‖ ≤
      C * x / Real.log x ^ A +
        K' * M * Real.sqrt (Q * E * F) * Real.log x ^ K' *
          (Real.sqrt ‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖ +
            Real.sqrt ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖)

/-- **Lichtman Lemma 4.7** (= Maynard II Lemma 6.10): `E₁ ≪ N²/(QDx^ε)`. -/
def Lemma47 : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    ‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖ ≤
      K * N ^ 2 / (Q * E * F * x ^ ε)

/-- **Lichtman Lemma 4.6 + Lemma 5.1** for one smooth pair `(e,f)`: `E₃ ≪ N²/(Qx^{ε/4})`,
uniformly in the cutoff exponent `Cl`. -/
def E3Bound : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∀ Cl : ℝ,
  ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
  ∀ e ∈ dyadic E, ∀ f ∈ dyadic F,
    ‖dispE3 α c c' a e f N M Q S R (dispH2 ε x M Q E F S R) Cl x‖ ≤
      K * N ^ 2 / (Q * x ^ (ε / 4))

end

end Goldbach1745928.V7.Lichtman
