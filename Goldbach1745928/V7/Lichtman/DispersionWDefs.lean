import Goldbach1745928.V7.Lichtman.DispersionCSX

/-!
# The dispersion sum split as `W - V - V' + U` (Maynard I, Lemmas 13.1–13.3, `E = 1`)

Notation for one tuple: `ℓ = q·(e·f)`, `ρᵢ = sᵢ·rᵢ`, `kᵢ = ℓ·ρᵢ`, weight `ψ₀(m/M)`, coefficients
`λᵢ = c(e,sᵢ) c'(f,rᵢ)`, `αₙ₁ αₙ₂`. A kernel `Φ ℓ ρ₁ ρ₂ m n₁ n₂` is summed by `kSum`.

* `indK a ℓ ρ m n = 1_{mn ≠ a} 1_{mn ≡ a (ℓρ)}`, `copK a ℓ ρ m n = 1_{mn ≠ a} 1_{(mn,ℓρ)=1}/φ(ℓρ)`;
* `dispSumX = kSum ΦW - kSum ΦV - kSum ΦV' + kSum ΦU` (`dispSumX_eq`, DispersionExpand.lean);
* common main term `Xmain = Σ λ₁λ₂ (M ψ̂₀(0)) φ(k₁k₂)/(k₁k₂ φ(k₁) φ(k₂)) A(k₁) A(k₂)`,
  `A(k) = Σ_{n∼N, (n,k)=1} αₙ`;
* leaves: `LeafU`, `LeafV` (trivial completion, power savings), `LeafWbad` (non-generic tuples),
  `LeafWgood` (CRT + Poisson → `M·E₂`, zero frequency `Ymain`), `LeafWmain` (`Ymain ≈ Xmain`,
  BDH for the SW sequence α).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

/-- The moduli `q ∼ Q`, `(q, a) = 1`. -/
def qSetA (a : ℤ) (Q : ℝ) : Finset ℕ := (dyadic Q).filter (fun q => q.Coprime a.natAbs)

/-- Generic tuple sum with kernel `Φ ℓ ρ₁ ρ₂ m n₁ n₂`. -/
def kSum (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ)
    (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) *
    ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
      (c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) *
        ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
          α n₁ * α n₂ * Φ (q * (e * f)) (s₁ * r₁) (s₂ * r₂) m n₁ n₂

/-- `1_{mn ≠ a} 1_{mn ≡ a (ℓρ)}`. -/
def indK (a : ℤ) (ℓ ρ m n : ℕ) : ℝ :=
  if ((m * n : ℕ) : ℤ) = a then 0 else
    if ((m * n : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ : ℕ) : ℤ)] then 1 else 0

/-- `1_{mn ≠ a} 1_{(mn, ℓρ) = 1} / φ(ℓρ)`. -/
def copK (a : ℤ) (ℓ ρ m n : ℕ) : ℝ :=
  if ((m * n : ℕ) : ℤ) = a then 0 else
    if (m * n).Coprime (ℓ * ρ) then 1 / ((ℓ * ρ).totient : ℝ) else 0

def ΦW (a : ℤ) (ℓ ρ₁ ρ₂ m n₁ n₂ : ℕ) : ℝ := indK a ℓ ρ₁ m n₁ * indK a ℓ ρ₂ m n₂
def ΦV (a : ℤ) (ℓ ρ₁ ρ₂ m n₁ n₂ : ℕ) : ℝ := indK a ℓ ρ₁ m n₁ * copK a ℓ ρ₂ m n₂
def ΦV' (a : ℤ) (ℓ ρ₁ ρ₂ m n₁ n₂ : ℕ) : ℝ := copK a ℓ ρ₁ m n₁ * indK a ℓ ρ₂ m n₂
def ΦU (a : ℤ) (ℓ ρ₁ ρ₂ m n₁ n₂ : ℕ) : ℝ := copK a ℓ ρ₁ m n₁ * copK a ℓ ρ₂ m n₂

/-- `A(k) = Σ_{n∼N, (n,k)=1} αₙ`. -/
def aCop (α : ℕ → ℝ) (N : ℝ) (k : ℕ) : ℝ := ∑ n ∈ dyadic N, if n.Coprime k then α n else 0

/-- The common main term of `W`, `V`, `U`. -/
def Xmain (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ) : ℝ :=
  ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
    ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
      (c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) *
        ((M * dyadicCutoffMass) *
          (((q * (e * f) * (s₁ * r₁)) * (q * (e * f) * (s₂ * r₂))).totient : ℝ) /
          ((((q * (e * f) * (s₁ * r₁)) * (q * (e * f) * (s₂ * r₂)) : ℕ) : ℝ) *
            ((q * (e * f) * (s₁ * r₁)).totient : ℝ) * ((q * (e * f) * (s₂ * r₂)).totient : ℝ))) *
        (aCop α N (q * (e * f) * (s₁ * r₁)) * aCop α N (q * (e * f) * (s₂ * r₂)))

/-- The generic tuples of `E₂` (`dispE3`'s conditions, with `ℓ = q(ef)`, `ρᵢ = sᵢrᵢ`). -/
def goodK (a : ℤ) (N Cl x : ℝ) (ℓ ρ₁ ρ₂ n₁ n₂ : ℕ) : Prop :=
  ρ₁.Coprime (a.natAbs * ρ₂) ∧ ρ₂.Coprime (a.natAbs * ℓ * ρ₁) ∧
    n₁ ≡ n₂ [MOD ℓ] ∧ n₁.Coprime (n₂ * ℓ * ρ₁) ∧ n₂.Coprime (n₁ * ℓ * ρ₂) ∧
    N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂|

def ΦWG (a : ℤ) (N Cl x : ℝ) (ℓ ρ₁ ρ₂ m n₁ n₂ : ℕ) : ℝ :=
  if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then ΦW a ℓ ρ₁ ρ₂ m n₁ n₂ else 0

def ΦWB (a : ℤ) (N Cl x : ℝ) (ℓ ρ₁ ρ₂ m n₁ n₂ : ℕ) : ℝ :=
  if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then 0 else ΦW a ℓ ρ₁ ρ₂ m n₁ n₂

/-- Zero frequency of the generic part of `W`. -/
def Ymain (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R Cl x : ℝ) : ℝ :=
  ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
    ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
      (c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) *
        ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
          (if goodK a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) n₁ n₂ then
            (M * dyadicCutoffMass) / ((q * (e * f) * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ) else 0)

/-! ### The leaves -/

/-- `U = Xmain + O(x²/(QEFM (log x)^{2A}))` (trivial completion in `m`). -/
def LeafU : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ c₀ : ℝ, 1 ≤ c₀ → ∀ A : ℝ, 0 < A →
  ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    |kSum α c c' a N M Q E F S R (ΦU a) - Xmain α c c' a N M Q E F S R| ≤
      C * x ^ 2 / (Q * E * F * M * Real.log x ^ (2 * A))

/-- `V = Xmain + O(x²/(QEFM (log x)^{2A}))` (completion in one progression; here the
non-zero frequencies are bounded trivially, since `N·QEF·SR ≤ x^{1-8ε}`). -/
def LeafV : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ c₀ : ℝ, 1 ≤ c₀ → ∀ A : ℝ, 0 < A →
  ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    |kSum α c c' a N M Q E F S R (ΦV a) - Xmain α c c' a N M Q E F S R| ≤
      C * x ^ 2 / (Q * E * F * M * Real.log x ^ (2 * A))

/-- Non-generic tuples of `W` (common prime factors `> z₀`, close pairs) are negligible. -/
def LeafWbad : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ c₀ : ℝ, 1 ≤ c₀ → ∀ A : ℝ, 0 < A →
  ∃ Cl₀ : ℝ, ∀ Cl : ℝ, Cl₀ ≤ Cl →
  ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    |kSum α c c' a N M Q E F S R (ΦWB a N Cl x)| ≤
      C * x ^ 2 / (Q * E * F * M * Real.log x ^ (2 * A))

/-- Generic tuples of `W`: CRT and Poisson in `m` give `Ymain + M·Re E₂ + O(...)`. -/
def LeafWgood : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ c₀ : ℝ, 1 ≤ c₀ → ∀ A : ℝ, 0 < A →
  ∀ Cl : ℝ, ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    |kSum α c c' a N M Q E F S R (ΦWG a N Cl x) - Ymain α c c' a N M Q E F S R Cl x| ≤
      C * x ^ 2 / (Q * E * F * M * Real.log x ^ (2 * A)) +
        M * ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖

/-- `Ymain = Xmain + O(...)`: removal of the generic conditions and BDH for `α`. -/
def LeafWmain : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∀ (B : ℕ) (K : ℝ → ℝ), ∀ A : ℝ, 0 < A →
  ∀ Cl : ℝ, 2 * A + 1 ≤ Cl → ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    SiegelWalfiszAt (fun n => (α n : ℂ)) N B K →
    |Ymain α c c' a N M Q E F S R Cl x - Xmain α c c' a N M Q E F S R| ≤
      C * x ^ 2 / (Q * E * F * M * Real.log x ^ (2 * A))

end

end Goldbach1745928.V7.Lichtman
