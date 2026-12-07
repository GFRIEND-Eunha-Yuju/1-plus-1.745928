import Goldbach1745928.V7.Spectral.Automorphic

/-!
# Spectral layer: published statements (owner: yuju)

Interfaces published here:

* `KuznetsovHyp D`, `KimSarnakHyp D`: the two external analytic inputs allowed by the
  project (Kuznetsov trace formula in Deshouillers–Iwaniec form with the standard
  Bessel-transform estimates; Kim–Sarnak `θ ≤ 7/64` at the archimedean and the finite places).
* `ABLFactorizationHyp D`: Lichtman Lemma 9.6 (Assing–Blomer–Li approximate
  factorization of `ρ_{j,1/s}(an)`, exponent `θ/2`), the source of the `a^θ` dependence in
  Theorem 1.8.  Third external hypothesis (user decision, wave 4): E. Assing, V. Blomer,
  J. Li, *Uniform Titchmarsh divisor problems*, Adv. Math. 393 (2021) 108076,
  DOI 10.1016/j.aim.2021.108076, Lemma 3.2.
* `LichtmanThm18`: Lichtman, arXiv:2309.08522v1, Theorem 1.8 (eqs. (1.8)–(1.9)) with
  `θ = 7/32`, and its `q₀ = 1` specialization `LichtmanThm18Q1`.  Lichtman proves only
  `q₀ = 1` (§§9–10 assume `q₀ = 1`, `t = 0`; general `q₀` is referred to Drappeau), and
  his §5 applies Theorem 1.8 only with `(C,D,N,R,S,q₀) → (C,B,Y,Z,1,1)`.  Consumers
  should use `LichtmanThm18Q1` unless they need general `q₀`.

## Modelling of the spectral data

Mathlib has no Maass forms, no Eisenstein series of `Γ₀(q)` at general cusps and no
Bessel functions of complex order.  The spectral data is an abstract parameter
`D : SpectralFamily` (one `SpectralData` per level `q`): a countable index type of a
Maass cusp-form basis with spectral parameters `κ j` (`λ_j = 1/4 + κ_j²`), Fourier
coefficients `ρ j σ n` at the cusp with scaling matrix `σ`, holomorphic coefficients
`ψ k j σ n` (`j < θ_k(q)`), Eisenstein coefficients `eis 𝔠 σ n r`.  The hypotheses are
statements about the same `D`.  Downstream theorems quantify over `D`, so
`∀ D, KuznetsovHyp D → KimSarnakHyp D → … → P` (with `P` not mentioning `D`) is
equivalent to `(∃ D, KuznetsovHyp D ∧ KimSarnakHyp D ∧ …) → P`; the true spectral data
of `Γ₀(q)` (orthonormal bases adapted to newforms as in ABL) is such a `D`.

The geometric side (`Γ₀(q) ⊂ SL₂(ℝ)`, scaling matrices, generalized Kloosterman sums
`S_{𝔞𝔟}(m,n;γ)`) is concrete, following DI §1.

The Bessel transforms `φ̃, φ̂, φ̌` (Lichtman (8.3)–(8.5)) are not given by formulas.  A
`BesselTransforms` is existentially quantified inside `KuznetsovHyp`, constrained by the
Kuznetsov identities and by the bounds of Lichtman Lemma 8.3 (= BHM Lemma 2.1, `Z = 1`)
and DI (8.3), stated for a subclass of DI's test functions.  Every field is a true
statement about the true transforms, so the abstraction only weakens the hypothesis.
Consumers only pass `hK : KuznetsovHyp D` around, so fields of `KuznetsovHyp` may be
refined later (e.g. a positive kernel for the DI spectral large sieve) without breaking
any consumer.

Conventions:
* exceptional eigenvalues: `κ_j = i t_j`, `0 < t_j < 1/2`; Lichtman's `X^{2iκ_j}` is
  `X^{2 t_j}`, Lichtman's `θ_q = √(1-4λ₁) = 2 t`, so Kim–Sarnak `θ ≤ 7/32` is `t_j ≤ 7/64`.
* `eis 𝔠 σ n r` stands for `|n|^{ir} φ_{𝔠σn}(1/2+ir)`; then Lichtman's
  `(n/m)^{ir} conj(φ_{𝔠𝔞m}) φ_{𝔠𝔟n}` is `conj(eis 𝔠 σa m r) * eis 𝔠 σb n r`.
* the `S(m,-n)` formula is stated in the basis-independent sesquilinear form
  `conj(ρ_{j𝔞}(m)) ρ_{j𝔟}(-n)`.  Lichtman's display (`ρ_{j𝔞}(m) ρ_{j𝔟}(n)`, no
  conjugation) presupposes a basis of real/even-odd forms.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- The additive character `e(x) = exp(2πix)`. -/
def eAdd (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- `SL₂(ℝ)`. -/
abbrev SL2R := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Matrix entry of an element of `SL₂(ℝ)`. -/
def ent (g : SL2R) (i j : Fin 2) : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) i j

/-- `g ∈ Γ₀(q)` inside `SL₂(ℝ)`: integer entries, lower-left entry divisible by `q`. -/
def InGamma0 (q : ℕ) (g : SL2R) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℤ, (∀ i j, ent g i j = (M i j : ℝ)) ∧ (q : ℤ) ∣ M 1 0

/-- `σ` is a scaling matrix of the cusp `𝔞 = σ∞` of `Γ₀(q)` (DI §1.1):
`σ⁻¹ Γ_𝔞 σ = {±(1 b; 0 1) : b ∈ ℤ}` where `Γ_𝔞` is the stabilizer of `𝔞`.  Equivalently,
`g` fixes `∞` and `σ g σ⁻¹ ∈ Γ₀(q)` iff `g = ±(1 b; 0 1)` with `b ∈ ℤ`. -/
def IsScalingMatrix (q : ℕ) (σ : SL2R) : Prop :=
  ∀ g : SL2R, (ent g 1 0 = 0 ∧ InGamma0 q (σ * g * σ⁻¹)) ↔
    ∃ b : ℤ, ent g 1 0 = 0 ∧ ent g 0 1 = b ∧
      ((ent g 0 0 = 1 ∧ ent g 1 1 = 1) ∨ (ent g 0 0 = -1 ∧ ent g 1 1 = -1))

/-- DI's scaling matrix `σ_{1/s} = (√r 0; s√r 1/√r)` of the cusp `1/s` of `Γ₀(rs)`,
`(r,s) = 1` (Lichtman §10).  (Defined as `1` when `r = 0`.) -/
def sigmaCusp (r s : ℕ) : SL2R :=
  if h : 0 < r then
    ⟨!![Real.sqrt r, 0; (s : ℝ) * Real.sqrt r, 1 / Real.sqrt r], by
      have hr : Real.sqrt (r : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast h)
      rw [Matrix.det_fin_two_of]
      field_simp
      ring⟩
  else 1

/-- Moduli `γ > 0` of `σ_𝔞⁻¹ Γ₀(q) σ_𝔟`: lower-left entries of its elements. -/
def modulusSet (q : ℕ) (σa σb : SL2R) : Set ℝ :=
  {γ | 0 < γ ∧ ∃ h : SL2R, InGamma0 q h ∧ ent (σa⁻¹ * h * σb) 1 0 = γ}

/-- Representatives of `B \ σ_𝔞⁻¹ Γ σ_𝔟 / B` with lower-left entry `γ > 0`: the pairs
(upper-left, lower-right) reduced to `[0, γ)`. -/
def doubleCosetReps (q : ℕ) (σa σb : SL2R) (γ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < γ ∧ 0 ≤ p.2 ∧ p.2 < γ ∧
    ∃ h : SL2R, InGamma0 q h ∧ ent (σa⁻¹ * h * σb) 1 0 = γ ∧
      ent (σa⁻¹ * h * σb) 0 0 = p.1 ∧ ent (σa⁻¹ * h * σb) 1 1 = p.2}

/-- Generalized Kloosterman sum (DI (1.3)):
`S_{𝔞𝔟}(m,n;γ) = ∑_{(a *; γ d) ∈ B \ σ_𝔞⁻¹Γσ_𝔟 / B} e((ma + nd)/γ)` (a finite sum). -/
def kloostermanSum (q : ℕ) (σa σb : SL2R) (m n : ℤ) (γ : ℝ) : ℂ :=
  ∑ᶠ p ∈ doubleCosetReps q σa σb γ, eAdd (((m : ℝ) * p.1 + (n : ℝ) * p.2) / γ)

/-- Geometric side of Kuznetsov: `∑_γ γ⁻¹ S_{𝔞𝔟}(m,n;γ) φ(4π√|mn|/γ)`. -/
def kloostermanSide (q : ℕ) (σa σb : SL2R) (m n : ℤ) (φ : ℝ → ℂ) : ℂ :=
  ∑' γ : modulusSet q σa σb,
    (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σa σb m n γ *
      φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)

/-- `W(n, z) = √y K_{iκ}(2π|n|y) e(nx)` (`z = x + iy`): DI's normalization of the Fourier
expansion `u(σ_𝔞 z) = √y ∑_{n ≠ 0} ρ_{j𝔞}(n) K_{iκ_j}(2π|n|y) e(nx)` (DI §1, also Drappeau
§2).  This is the normalization in which both Kuznetsov formulas (Lichtman (8.1)–(8.2) and
the second kind) hold with `n`-independent weights; Iwaniec's `2√(|n|y)K_{iκ}(2π|n|y)`
differs by the factor `2√|n|` (wave 6 fix; the wave-1 version used Iwaniec's `W`, which is
incompatible with `KuznetsovIdentity`).  (`0` for `n = 0`.) -/
def maassWhittaker (κ : ℂ) (n : ℤ) (z : UpperHalfPlane) : ℂ :=
  if n = 0 then 0 else
    ((Real.sqrt z.im : ℝ) : ℂ) *
      besselK (I * κ) (2 * Real.pi * |(n : ℝ)| * z.im) * eAdd ((n : ℝ) * z.re)

/-- Spectral data for `Γ₀(q)` (one level `q`).

The index sets, spectral parameters and Fourier coefficients of an orthonormal basis of
Maass cusp forms, of orthonormal bases of holomorphic cusp forms, and Eisenstein
coefficients.  Since wave 2 the Maass and holomorphic bases are *actual functions on `ℍ`*
(fields `form`, `holoForm`), the coefficients `ρ`, `ψ` are tied to them by their Fourier
expansions at every cusp (`fourier`, `holoFourier`), and each basis element is *adapted to
newforms* (`decomp`, `holoDecomp`): `u_j(z) = ∑_{ℓ ∣ q/M_j} ξ_j(ℓ) f_j(ℓz)` with `f_j` a
newform of level `M_j ∣ q` (Iwaniec–Luo–Sarnak §2, Blomer–Milićević §5, ABL §3).
These fields are *definitions of the chosen basis*, not analytic claims: such a basis
exists (Atkin–Lehner), and Kuznetsov holds for every orthonormal basis.  They are what
lets Lichtman Lemma 9.6 be proved (`Hecke.lean`, owner abl) instead of assumed.
Orthonormality is not a field: it is used only through `KuznetsovHyp`.
The Eisenstein data `eis` is still abstract (see notes, design item E). -/
structure SpectralData (q : ℕ) where
  /-- index type of an orthonormal basis `{u_j}` of Maass cusp forms -/
  MaassIdx : Type
  maassCountable : Countable MaassIdx
  /-- spectral parameter, `λ_j = 1/4 + κ_j²` -/
  κ : MaassIdx → ℂ
  /-- `κ_j ≥ 0` real, or `κ_j = i t` with `0 < t < 1/2` (exceptional: `0 < λ_j < 1/4`) -/
  κ_spec : ∀ j, ((κ j).im = 0 ∧ 0 ≤ (κ j).re) ∨
    ((κ j).re = 0 ∧ 0 < (κ j).im ∧ (κ j).im < 1 / 2)
  /-- Fourier coefficient `ρ_{j𝔞}(n)` at the cusp with scaling matrix `σ` -/
  ρ : MaassIdx → SL2R → ℤ → ℂ
  /-- the basis element `u_j` as a function on `ℍ` -/
  form : MaassIdx → UpperHalfPlane → ℂ
  form_cusp : ∀ j, IsMaassCuspForm q (κ j) (form j)
  /-- DI (1.15): `u_j(σz) = ∑_{n≠0} ρ_{jσ}(n) W_{s_j}(nz)` at every scaling matrix `σ` -/
  fourier : ∀ j (σ : SL2R), IsScalingMatrix q σ → ∀ z : UpperHalfPlane,
    form j (σ • z) = ∑' n : ℤ, ρ j σ n * maassWhittaker (κ j) n z
  /-- level `M_j ∣ q` of the newform underlying `u_j` -/
  newLevel : MaassIdx → ℕ
  newLevel_dvd : ∀ j, newLevel j ∣ q
  /-- the newform `f_j` and its normalized Hecke eigenvalues `λ_{f_j}(n)` -/
  newform : MaassIdx → UpperHalfPlane → ℂ
  newEig : MaassIdx → ℕ → ℂ
  newform_spec : ∀ j, IsMaassNewform (newLevel j) (κ j) (newform j) (newEig j)
  /-- `u_j(z) = ∑_{ℓ ∣ q/M_j} ξ_j(ℓ) f_j(ℓz)` -/
  oldCoeff : MaassIdx → ℕ → ℂ
  decomp : ∀ j z, form j z =
    ∑ ℓ ∈ (q / newLevel j).divisors, oldCoeff j ℓ * newform j (affineMap ℓ 0 1 z)
  /-- `θ_k(q)`: dimension of the space of weight-`k` cusp forms -/
  holoDim : ℕ → ℕ
  /-- holomorphic coefficient `ψ_{jk}(𝔞, n)` (DI normalization) -/
  ψ : (k : ℕ) → Fin (holoDim k) → SL2R → ℤ → ℂ
  /-- the holomorphic basis element `f_{jk}` -/
  holoForm : (k : ℕ) → Fin (holoDim k) → UpperHalfPlane → ℂ
  holoForm_cusp : ∀ (k : ℕ) j, IsHoloCuspForm q (k : ℤ) (holoForm k j)
  /-- DI (1.24): `j_σ(z)^{-k} f_{jk}(σz) = ∑_{n ≥ 1} ψ_{jk}(𝔞,n) e(nz)` -/
  holoFourier : ∀ (k : ℕ) j (σ : SL2R), IsScalingMatrix q σ → ∀ z : UpperHalfPlane,
    holoForm k j (σ • z) * ((ent σ 1 0 : ℂ) * (z : ℂ) + (ent σ 1 1 : ℂ)) ^ (-(k : ℤ)) =
      ∑' n : ℕ, ψ k j σ ((n : ℤ) + 1) *
        Complex.exp (2 * Real.pi * I * ((n : ℂ) + 1) * (z : ℂ))
  holoNewLevel : (k : ℕ) → Fin (holoDim k) → ℕ
  holoNewLevel_dvd : ∀ (k : ℕ) j, holoNewLevel k j ∣ q
  holoNewform : (k : ℕ) → Fin (holoDim k) → UpperHalfPlane → ℂ
  holoNewEig : (k : ℕ) → Fin (holoDim k) → ℕ → ℂ
  holoNewform_spec : ∀ (k : ℕ) j,
    IsHoloNewform (holoNewLevel k j) (k : ℤ) (holoNewform k j) (holoNewEig k j)
  holoOldCoeff : (k : ℕ) → Fin (holoDim k) → ℕ → ℂ
  /-- `f_{jk}(z) = ∑_{ℓ ∣ q/M} ξ(ℓ) ℓ^{k/2} f(ℓz)` (the factor `ℓ^{k/2}` absorbed in `ξ`) -/
  holoDecomp : ∀ (k : ℕ) j z, holoForm k j z =
    ∑ ℓ ∈ (q / holoNewLevel k j).divisors,
      holoOldCoeff k j ℓ * holoNewform k j (affineMap ℓ 0 1 z)
  /-- index type of the inequivalent cusps `𝔠` (Eisenstein series) -/
  CuspIdx : Type
  cuspFintype : Fintype CuspIdx
  /-- `eis 𝔠 σ n r = |n|^{ir} φ_{𝔠σn}(1/2 + ir)` -/
  eis : CuspIdx → SL2R → ℤ → ℝ → ℂ

attribute [instance] SpectralData.maassCountable SpectralData.cuspFintype

/-- Spectral data for every level `q`. -/
abbrev SpectralFamily := (q : ℕ) → SpectralData q

/-- Exceptional index: `λ_j < 1/4`, i.e. `κ_j = i t_j` with `t_j > 0`. -/
def SpectralData.IsExceptional {q : ℕ} (D : SpectralData q) (j : D.MaassIdx) : Prop :=
  0 < (D.κ j).im

/-- Abstract Bessel–Kuznetsov transforms `φ̃(ℓ)`, `φ̂(r)`, `φ̌(r)` (Lichtman (8.3)–(8.5)).
No formula is imposed; see `BesselBounds` and `KuznetsovIdentity`. -/
structure BesselTransforms where
  tilde : (ℝ → ℂ) → ℕ → ℂ
  hat : (ℝ → ℂ) → ℂ → ℂ
  check : (ℝ → ℂ) → ℂ → ℂ

/-- Admissible test functions for Kuznetsov (DI Theorem 1): `C³`, compact support in
`(0,∞)`. -/
def KuzTest (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 3 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioi 0

/-- Holomorphic summand of the spectral side, indexed by `⟨k, j⟩`; zero unless `k` is even
and `k ≥ 2`:  `i^k (k-1)! (4π√(mn))^{1-k} conj(ψ_{jk}(𝔞,m)) ψ_{jk}(𝔟,n) φ̃(k-1)`. -/
def holoTerm {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σa σb : SL2R) (m n : ℕ)
    (φ : ℝ → ℂ) (p : Σ k : ℕ, Fin (D.holoDim k)) : ℂ :=
  if Even p.1 ∧ 2 ≤ p.1 then
    Complex.I ^ p.1 * ((p.1 - 1).factorial : ℂ) /
      ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) : ℝ) : ℂ) ^ (p.1 - 1) *
      conj (D.ψ p.1 p.2 σa m) * D.ψ p.1 p.2 σb n * T.tilde φ (p.1 - 1)
  else 0

/-- Maass summand, `S(m,n)` formula: `conj(ρ_{j𝔞}(m)) ρ_{j𝔟}(n) φ̂(κ_j) / cosh(πκ_j)`. -/
def maassTermPlus {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σa σb : SL2R) (m n : ℕ)
    (φ : ℝ → ℂ) (j : D.MaassIdx) : ℂ :=
  conj (D.ρ j σa m) * D.ρ j σb n * T.hat φ (D.κ j) / Complex.cosh (Real.pi * D.κ j)

/-- Maass summand, `S(m,-n)` formula: `conj(ρ_{j𝔞}(m)) ρ_{j𝔟}(-n) φ̌(κ_j) / cosh(πκ_j)`. -/
def maassTermMinus {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σa σb : SL2R) (m n : ℕ)
    (φ : ℝ → ℂ) (j : D.MaassIdx) : ℂ :=
  conj (D.ρ j σa m) * D.ρ j σb (-(n : ℤ)) * T.check φ (D.κ j) /
    Complex.cosh (Real.pi * D.κ j)

/-- Eisenstein integrand, `S(m,n)` formula. -/
def eisTermPlus {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σa σb : SL2R) (m n : ℕ)
    (φ : ℝ → ℂ) (c : D.CuspIdx) (r : ℝ) : ℂ :=
  conj (D.eis c σa m r) * D.eis c σb n r * T.hat φ r

/-- Eisenstein integrand, `S(m,-n)` formula. -/
def eisTermMinus {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σa σb : SL2R) (m n : ℕ)
    (φ : ℝ → ℂ) (c : D.CuspIdx) (r : ℝ) : ℂ :=
  conj (D.eis c σa m r) * D.eis c σb (-(n : ℤ)) r * T.check φ r

/-- The Kuznetsov trace formula (DI Theorem 1, Lichtman Theorem 8.1) for `Γ₀(q)`, all
cusps `𝔞, 𝔟` with scaling matrices `σa, σb`, all `m, n ≥ 1` and admissible `φ`:
absolute convergence of the spectral side and the two identities (`S(m,n)` and
`S(m,-n)`). -/
def KuznetsovIdentity (D : SpectralFamily) (T : BesselTransforms) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ σa σb : SL2R, IsScalingMatrix q σa → IsScalingMatrix q σb →
  ∀ m n : ℕ, 0 < m → 0 < n → ∀ φ : ℝ → ℂ, KuzTest φ →
    (Summable (holoTerm (D q) T σa σb m n φ) ∧
     Summable (maassTermPlus (D q) T σa σb m n φ) ∧
     (∀ c, MeasureTheory.Integrable (eisTermPlus (D q) T σa σb m n φ c)) ∧
     kloostermanSide q σa σb m n φ =
       (1 / (2 * Real.pi) : ℂ) * ∑' p, holoTerm (D q) T σa σb m n φ p
       + ∑' j, maassTermPlus (D q) T σa σb m n φ j
       + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTermPlus (D q) T σa σb m n φ c r) ∧
    (Summable (maassTermMinus (D q) T σa σb m n φ) ∧
     (∀ c, MeasureTheory.Integrable (eisTermMinus (D q) T σa σb m n φ c)) ∧
     kloostermanSide q σa σb m (-(n : ℤ)) φ =
       ∑' j, maassTermMinus (D q) T σa σb m n φ j
       + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTermMinus (D q) T σa σb m n φ c r)

/-! ### Kuznetsov formula of the second kind (wave 6) -/

/-- The Bessel function `J_ν(x) = ∑_{k ≥ 0} (-1)^k (x/2)^{2k+ν} / (k! Γ(k+ν+1))` for `x > 0`
(principal powers; the series converges absolutely for `ν ∉ {-1, -2, …}`, in particular for
`ν = 2it`, `t ∈ ℝ`, which is the only use). -/
def besselJ (ν : ℂ) (x : ℝ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * ((x / 2 : ℝ) : ℂ) ^ (2 * (k : ℂ) + ν) /
    ((k.factorial : ℂ) * Complex.Gamma ((k : ℂ) + ν + 1))

/-- The Kuznetsov transform of the second kind (DI §1, Iwaniec *Spectral methods* (9.15)):
`h⁺(x) = (2i/π) ∫_ℝ J_{2it}(x) h(t) t / cosh(πt) dt`. -/
def plusTransform (h : ℂ → ℂ) (x : ℝ) : ℂ :=
  (2 * I / Real.pi) *
    ∫ t : ℝ, besselJ (2 * I * t) x * h t * t / Complex.cosh (Real.pi * t)

/-- Admissible spectral test functions (DI Theorem 1, Iwaniec Theorem 9.3): `h` even,
holomorphic in a strip `|Im t| < 1/2 + δ`, and `h(t) ≪ (1 + |t|)^{-2-δ}` there. -/
def KuzTest2 (h : ℂ → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ (∀ z, h (-z) = h z) ∧
    DifferentiableOn ℂ h {z : ℂ | |z.im| < 1 / 2 + δ} ∧
    ∃ C : ℝ, ∀ z : ℂ, |z.im| < 1 / 2 + δ → ‖h z‖ ≤ C * (1 + ‖z‖) ^ (-(2 + δ))

/-- Maass summand of the second kind: `conj(ρ_{j𝔞}(m)) ρ_{j𝔞}(n) h(κ_j) / cosh(πκ_j)`. -/
def maassTerm2 {q : ℕ} (D : SpectralData q) (σ : SL2R) (m n : ℕ) (h : ℂ → ℂ)
    (j : D.MaassIdx) : ℂ :=
  conj (D.ρ j σ m) * D.ρ j σ n * h (D.κ j) / Complex.cosh (Real.pi * D.κ j)

/-- Eisenstein integrand of the second kind. -/
def eisTerm2 {q : ℕ} (D : SpectralData q) (σ : SL2R) (m n : ℕ) (h : ℂ → ℂ)
    (c : D.CuspIdx) (r : ℝ) : ℂ :=
  conj (D.eis c σ m r) * D.eis c σ n r * h r

/-- **The Kuznetsov formula of the second kind** (Deshouillers–Iwaniec 1982, §1 and
Theorem 1; Iwaniec, *Spectral methods*, Theorem 9.3; Lichtman §8), for `Γ₀(q)`, a cusp
`𝔞 = 𝔟` with scaling matrix `σ`, `m, n ≥ 1` and admissible `h`:
`∑_j h(κ_j) conj(ρ_{j𝔞}(m)) ρ_{j𝔞}(n) / cosh(πκ_j)
   + (1/π) ∑_𝔠 ∫ h(r) conj(eis 𝔠 σ m r) eis 𝔠 σ n r dr
 = α δ_{mn} ∫ h(t) t tanh(πt) dt + β ∑_γ γ⁻¹ S_{𝔞𝔞}(m,n;γ) h⁺(4π√(mn)/γ)`,
with absolute convergence of every term.

In DI's normalization `α = π^{-2}`, `β = 1`.  Modelling choice: the two normalizing constants
are existentially quantified (`α > 0`, `β ≠ 0` real, uniform in all other data), so the
hypothesis is insensitive to the conventions for the Petersson measure and the sign of
`h⁺`; this only weakens it and is immaterial for `≪`-bounds.  It fixes the normalization of
the Maass coefficients `ρ` up to one global constant (which the first-kind identity then
pins down), unlike `KuznetsovIdentity` alone (see `SpectralLargeSieve`). -/
def KuznetsovSecondKind (D : SpectralFamily) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ β ≠ 0 ∧
  ∀ q : ℕ, 1 ≤ q → ∀ σ : SL2R, IsScalingMatrix q σ →
  ∀ m n : ℕ, 0 < m → 0 < n → ∀ h : ℂ → ℂ, KuzTest2 h →
    Summable (maassTerm2 (D q) σ m n h) ∧
    (∀ c, MeasureTheory.Integrable (eisTerm2 (D q) σ m n h c)) ∧
    Summable (fun γ : modulusSet q σ σ =>
      (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        plusTransform h (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)) ∧
    ∑' j, maassTerm2 (D q) σ m n h j
        + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisTerm2 (D q) σ m n h c r =
      (if m = n then (α : ℂ) * ∫ t : ℝ, h t * t * Real.tanh (Real.pi * t) else 0)
        + (β : ℂ) * kloostermanSide q σ σ m n (plusTransform h)

/-- Test-function class for the Bessel bounds: smooth, supported in `[X, 8X]`,
`|f^{(k)}| ≤ B X^{-k}` for `k ≤ 2`.  This is a subclass of DI Lemma 7.1's class
(`‖f‖_∞ ≤ 1, ‖f'‖₁ ≪ 1, ‖f''‖₁ ≪ 1/X`, after scaling by `B`), so the bounds below are
instances of Lichtman Lemma 8.3 (BHM Lemma 2.1 with `Z = 1`). -/
def BesselBumpClass (B X : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ Function.support f ⊆ Set.Icc X (8 * X) ∧
    ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k f x‖ ≤ B * X ^ (-(k : ℝ))

/-- Bounds for the Bessel transforms: Lichtman Lemma 8.3, eqs. (8.7)–(8.10), and the
lower bound DI (8.3) / Lichtman (9.3) for the exceptional spectrum. -/
structure BesselBounds (T : BesselTransforms) : Prop where
  /-- (8.7) with a log loss (wave 10):
  `f̌(it), f̂(it) ≪ (1 + X^{-2t})(1 + |log X|)/(1 + X)` for `t ∈ (0, 1/2)`.
  Lichtman (8.11) / BHM Lemma 2.1 state it without the factor `1 + |log X|`; that form is false
  for the true transforms as `t → 0⁺`, `X → 0` (ratio `≍ min(1/t, log(1/X))`, hypaudit,
  HYPOTHESIS_AUDIT.md §1a, `scripts_hypaudit/exc_upper.py`).  The true bound is
  `≪ (1 + X^{-2t}) min(1/t, 1 + |log X|)/(1 + X)`, so this field is weaker than the truth. -/
  exceptional : ∀ B : ℝ, ∃ Cb : ℝ, ∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass B X f →
    ∀ t : ℝ, 0 < t → t < 1 / 2 →
      ‖T.hat f (t * I)‖ ≤ Cb * (1 + X ^ (-2 * t)) * (1 + |Real.log X|) / (1 + X) ∧
      ‖T.check f (t * I)‖ ≤ Cb * (1 + X ^ (-2 * t)) * (1 + |Real.log X|) / (1 + X)
  /-- (8.8): `f̌(r), f̂(r), f̃(ℓ) ≪ (1 + |log X|)/(1 + X)` -/
  real : ∀ B : ℝ, ∃ Cb : ℝ, ∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass B X f →
    (∀ r : ℝ, ‖T.hat f r‖ ≤ Cb * (1 + |Real.log X|) / (1 + X) ∧
      ‖T.check f r‖ ≤ Cb * (1 + |Real.log X|) / (1 + X)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde f ℓ‖ ≤ Cb * (1 + |Real.log X|) / (1 + X))
  /-- (8.9): `≪ |r|^{-3/2} + X/|r|²` for `|r| ≥ 1` -/
  large : ∀ B : ℝ, ∃ Cb : ℝ, ∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass B X f →
    (∀ r : ℝ, 1 ≤ |r| →
      ‖T.hat f r‖ ≤ Cb * (|r| ^ (-(3 / 2 : ℝ)) + X / |r| ^ 2) ∧
      ‖T.check f r‖ ≤ Cb * (|r| ^ (-(3 / 2 : ℝ)) + X / |r| ^ 2)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ →
      ‖T.tilde f ℓ‖ ≤ Cb * ((ℓ : ℝ) ^ (-(3 / 2 : ℝ)) + X / (ℓ : ℝ) ^ 2))
  /-- (8.10): `≪ |r|^{-5/2} + X/|r|³` for `|r| ≥ max(2X, 1)` -/
  veryLarge : ∀ B : ℝ, ∃ Cb : ℝ, ∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass B X f →
    (∀ r : ℝ, max (2 * X) 1 ≤ |r| →
      ‖T.hat f r‖ ≤ Cb * (|r| ^ (-(5 / 2 : ℝ)) + X / |r| ^ 3) ∧
      ‖T.check f r‖ ≤ Cb * (|r| ^ (-(5 / 2 : ℝ)) + X / |r| ^ 3)) ∧
    (∀ ℓ : ℕ, max (2 * X) 1 ≤ (ℓ : ℝ) →
      ‖T.tilde f ℓ‖ ≤ Cb * ((ℓ : ℝ) ^ (-(5 / 2 : ℝ)) + X / (ℓ : ℝ) ^ 3))
  /-- DI (8.3): for a fixed nonnegative bump `w` on `[1,2]` and `φ(x) = w(x/Y)` with `Y`
  small, `φ̂(it)` is real, of a fixed sign, and `|φ̂(it)| ≫ Y^{-2t}` for `t ∈ (0, 1/4]`. -/
  exceptionalLower : ∃ w : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) w ∧
    Function.support w ⊆ Set.Icc 1 2 ∧ (∀ x, (w x).im = 0 ∧ 0 ≤ (w x).re) ∧
    ∃ Y0 : ℝ, 0 < Y0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ Y : ℝ, 0 < Y → Y ≤ Y0 → ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
        (T.hat (fun x => w (x / Y)) (t * I)).im = 0 ∧
        c * Y ^ (-2 * t) ≤ sgn * (T.hat (fun x => w (x / Y)) (t * I)).re

/-- Dyadic range `n ∼ N`, i.e. `N < n ≤ 2N`. -/
def dyadic (N : ℝ) : Finset ℕ := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊

/-- The cusps used by Lichtman, with DI's cusp parameter `μ(𝔞)`:
`∞` of `Γ₀(q)` with `σ = 1`, `μ = 1/q`; and `1/s` of `Γ₀(rs)`, `(r,s) = 1`, with
`σ = sigmaCusp r s`, `μ = (s, r)/(rs) = 1/(rs)`. -/
inductive LichtmanCusp : ℕ → SL2R → ℝ → Prop
  | infty (q : ℕ) (hq : 1 ≤ q) : LichtmanCusp q 1 (1 / q)
  | invS (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (h : Nat.Coprime r s) :
      LichtmanCusp (r * s) (sigmaCusp r s) (1 / ((r : ℝ) * s))

/-- `∑_{n∼N} a_n ρ_{jσ}(n)`. -/
def maassLin {q : ℕ} (D : SpectralData q) (j : D.MaassIdx) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) : ℂ :=
  ∑ n ∈ dyadic N, a n * D.ρ j σ n

/-- `‖a_N‖₂² = ∑_{n∼N} |a_n|²`. -/
def l2sq (N : ℝ) (a : ℕ → ℂ) : ℝ := ∑ n ∈ dyadic N, ‖a n‖ ^ 2

/-- `∑_{n∼N} a_n n^{-(k-1)/2} ψ_{jk}(𝔞,n)`. -/
def holoLin {q : ℕ} (D : SpectralData q) (k : ℕ) (j : Fin (D.holoDim k)) (σ : SL2R) (N : ℝ)
    (a : ℕ → ℂ) : ℂ :=
  ∑ n ∈ dyadic N, a n * (((n : ℝ) ^ (-((k : ℝ) - 1) / 2) : ℝ) : ℂ) * D.ψ k j σ n

/-- `∑_{n∼N} a_n n^{ir} φ_{𝔠𝔞n}(1/2+ir)` (`= ∑ a_n eis 𝔠 σ n r`). -/
def eisLin {q : ℕ} (D : SpectralData q) (c : D.CuspIdx) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ)
    (r : ℝ) : ℂ :=
  ∑ n ∈ dyadic N, a n * D.eis c σ n r

/-- **The spectral large sieve** (Deshouillers–Iwaniec, Invent. Math. 70 (1982), Theorem 2;
Lichtman Theorem 8.2), for the cusps `LichtmanCusp`: each of (8.6), (8.7), (8.8) is
`≪_ε (K² + μ(𝔞) N^{1+ε}) ‖a_N‖²`.  The Eisenstein part includes the (true) integrability
of `r ↦ |∑ a_n n^{ir} φ_{𝔠𝔞n}(1/2+ir)|²` on `[-K, K]`, since `eis` is abstract.

This is a *statement* (wave 6, user decision), not a hypothesis: it is to be proved from
`KuznetsovHyp` (`spectralLargeSieve_of_kuznetsov`, owner spec1) via the formula of the
second kind, positivity of the test function and the Weil bound. -/
structure SpectralLargeSieve (D : SpectralFamily) : Prop where
  maass : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
      ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
          ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
        Cε * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a
  holo : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∑ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even, ∑ j : Fin ((D q).holoDim k),
          ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
            ‖holoLin (D q) k j σ N a‖ ^ 2 ≤
        Cε * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a
  eis : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      (∀ c, MeasureTheory.IntegrableOn (fun r => ‖eisLin (D q) c σ N a r‖ ^ 2)
        (Set.Icc (-K) K)) ∧
      ∑ c, ∫ r in (-K)..K, ‖eisLin (D q) c σ N a r‖ ^ 2 ≤
        Cε * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a

/-- **External hypothesis 1: the Kuznetsov trace formula** (DI Theorem 1) for the spectral
data `D`: the formulas of the first kind (Lichtman (8.1)–(8.2), with Bessel transforms
satisfying the standard estimates of Lichtman Lemma 8.3) and of the second kind
(`KuznetsovSecondKind`, which fixes the normalization of the `ρ_{j𝔞}(n)`). -/
structure KuznetsovHyp (D : SpectralFamily) : Prop where
  kuznetsov : ∃ T : BesselTransforms, BesselBounds T ∧ KuznetsovIdentity D T
  secondKind : KuznetsovSecondKind D
  /-- **Mehler–Sonine form of `h⁺`** (standard Bessel-transform identity used by DI §1/§7;
  request spec1, wave 6).  For `KuzTest2 h` and `x > 0`:
  `h⁺(x) = (4/π²) ∫_0^∞ cos(x cosh u) H(u) du`, `H(u) = ∫_ℝ h(t) t tanh(πt) cos(2tu) dt`.
  Derivation (checked, yuju): Watson §6.21 / DLMF 10.9.8,
  `J_ν(x) = (2/π)∫_0^∞ sin(x cosh u − νπ/2) cosh(νu) du` (`|Re ν| < 1`, `x > 0`), gives
  `J_ν − J_{−ν} = −(4/π) sin(νπ/2) ∫_0^∞ cos(x cosh u) cosh(νu) du`; with `ν = 2it`
  (`sin(iπt) = i sinh πt`, `cosh(2itu) = cos 2tu`) and `h` even,
  `∫ J_{2it} h t/cosh(πt) = ½∫ (J_{2it} − J_{−2it}) h t/cosh(πt)`, so the constant is
  `(2i/π)·½·(−4i/π) = 4/π²`.  Both integrals converge absolutely: shifting the `t`-contour
  to `|Im t| = 1/2 − η` gives `H(u) ≪_η e^{−(1−2η)u}`.  This is a classical theorem
  (provable from the definitions, not an arithmetic input); it is recorded here because its
  proof (Mehler–Sonine and a conditionally convergent Fubini) is long and off the V7 path. -/
  mehlerSonine : ∀ h : ℂ → ℂ, KuzTest2 h → ∀ x : ℝ, 0 < x →
    plusTransform h x = ((4 / Real.pi ^ 2 : ℝ) : ℂ) *
      ∫ u in Set.Ioi (0 : ℝ), (Real.cos (x * Real.cosh u) : ℂ) *
        ∫ t : ℝ, h t * t * Real.tanh (Real.pi * t) * Real.cos (2 * t * u)
  /-- **Petersson formula** (wave 9, added because the holomorphic part of DI Theorem 2 is
  not derivable from the other fields: the second kind has no holomorphic term and the
  first kind has the abstract transform `T.tilde`).  Iwaniec, *Topics in classical
  automorphic forms*, Theorem 3.6; DI 1982 §1 (the holomorphic input of their Theorem 1):
  for `Γ₀(q)`, a cusp with scaling matrix `σ`, even `k ≥ 2` and `m, n ≥ 1`,
  `Γ(k-1)/(4π√(mn))^{k-1} ∑_j conj(ψ_{jk}(𝔞,m)) ψ_{jk}(𝔞,n)
     = α δ_{mn} + β · 2π i^{-k} ∑_γ γ⁻¹ S_{𝔞𝔞}(m,n;γ) J_{k-1}(4π√(mn)/γ)`.
  Iwaniec's normalization (Petersson product `∫ f ḡ y^k dμ`, coefficients as in
  `holoFourier`) has `α = β = 1`; as in `KuznetsovSecondKind` the constants are existential
  (`α > 0`, `β ≠ 0`, uniform in `q, σ, k, m, n`), which only weakens the field.  The
  `γ`-series converges absolutely (`J_{k-1}(x) ≪ x^{k-1}`, `k ≥ 2`, and `S ≪ γ`). -/
  petersson : ∃ α β : ℝ, 0 < α ∧ β ≠ 0 ∧
    ∀ q : ℕ, 1 ≤ q → ∀ σ : SL2R, IsScalingMatrix q σ →
    ∀ k : ℕ, Even k → 2 ≤ k → ∀ m n : ℕ, 0 < m → 0 < n →
      Summable (fun γ : modulusSet q σ σ =>
        (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
          besselJ ((k : ℂ) - 1) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)) ∧
      (((k - 2).factorial : ℝ) : ℂ) /
          ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) : ℝ) : ℂ) ^ (k - 1) *
          ∑ j : Fin ((D q).holoDim k), conj ((D q).ψ k j σ m) * (D q).ψ k j σ n =
        (if m = n then (α : ℂ) else 0) +
          (β : ℂ) * (2 * Real.pi * (-1 : ℂ) ^ (k / 2)) *
            kloostermanSide q σ σ m n (besselJ ((k : ℂ) - 1))

/-- **External hypothesis 2: Kim–Sarnak** (Kim, JAMS 2003, Appendix 2 with Sarnak;
Blomer–Brumley 2011 for the formulation at all places), with `θ = 7/64`:

* `exceptional_bound` (archimedean place): every exceptional parameter of the spectral
  data satisfies `t_j ≤ 7/64`, i.e. `θ_q ≤ 7/32` in Lichtman's normalization
  (Definition 1.6).
* `maass_hecke` (finite places): every Hecke–Maass newform `f` of level `M` has
  `|λ_f(p)| ≤ p^{7/64} + p^{-7/64}` for every prime `p ∤ M` (normalized eigenvalues,
  Ramanujan would be `≤ 2`).
* `holo_hecke`: the same bound for holomorphic newforms.  Modelling choice: this is a
  consequence of Deligne's theorem (`|λ_f(p)| ≤ 2`) and also of Kim–Sarnak (which covers
  every cuspidal representation of `GL₂/ℚ`); it is needed for the holomorphic part of
  Lichtman Lemma 9.6 and is included here rather than as a third hypothesis.

At primes `p ∣ M` no hypothesis is needed (`|λ_f(p)| ≤ 1` is part of newform theory,
to be proved in `Hecke.lean`).  The finite-place fields do not mention `D`: they are
statements about all newforms. -/
structure KimSarnakHyp (D : SpectralFamily) : Prop where
  exceptional_bound : ∀ q : ℕ, 1 ≤ q → ∀ j : (D q).MaassIdx, ((D q).κ j).im ≤ 7 / 64
  maass_hecke : ∀ (M : ℕ) (κ : ℂ) (f : UpperHalfPlane → ℂ) (ev : ℕ → ℂ),
    IsMaassNewform M κ f ev → ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      ‖ev p‖ ≤ (p : ℝ) ^ (7 / 64 : ℝ) + (p : ℝ) ^ (-(7 / 64 : ℝ))
  holo_hecke : ∀ (M : ℕ) (k : ℤ) (f : UpperHalfPlane → ℂ) (ev : ℕ → ℂ),
    IsHoloNewform M k f ev → ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      ‖ev p‖ ≤ (p : ℝ) ^ (7 / 64 : ℝ) + (p : ℝ) ^ (-(7 / 64 : ℝ))

/-- `{n'' : 1 ≤ n'' ≤ M, n'' ∣ a^∞}` (every prime factor of `n''` divides `a`). -/
def smoothDivisors (a : ℤ) (M : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊M⌋₊).filter (fun n => n.primeFactors ⊆ a.natAbs.primeFactors)

/-- Coprime part of the dyadic range: `n ∼ N` with `(n, a) = 1`. -/
def dyadicCoprime (a : ℤ) (N : ℝ) : Finset ℕ :=
  (dyadic N).filter (fun n => Int.gcd n a = 1)

/-- `∑_{n∼N} b_n F(an)` and its coprime pieces `∑_{n∼N/n'', (n,a)=1} b_{nn''} F(n)`. -/
def ablLeft (a : ℤ) (N : ℝ) (b : ℕ → ℂ) (F : ℤ → ℂ) : ℂ :=
  ∑ n ∈ dyadic N, b n * F (a * n)

def ablPiece (a : ℤ) (N : ℝ) (b : ℕ → ℂ) (F : ℤ → ℂ) (n'' : ℕ) : ℂ :=
  ∑ n ∈ dyadicCoprime a (N / n''), b (n * n'') * F n

/-- Twisted coprime piece `∑_{n∼N/n'', (n,a)=1} b_{nn''} u(n) F(n)` (ABL (3.7) with `K = 1`). -/
def ablPieceTw (a : ℤ) (N : ℝ) (b : ℕ → ℂ) (F : ℤ → ℂ) (u : ℕ → ℂ) (n'' : ℕ) : ℂ :=
  ∑ n ∈ dyadicCoprime a (N / n''), b (n * n'') * u n * F n

/-- The ABL inequality in *spectrally averaged* (basis-independent), *twisted* form, for fixed
`a, N, b`, a family of twists `u n''` (one per piece) and a family `F i` of coefficient
functions with nonnegative weights `w i`: if every twisted piece is square-summable against
the weights, then so is the left side, and
`(∑_i w_i |∑_{n∼N} b_n F_i(an)|²)^{1/2} ≤ C_ε (|a|Nrs)^ε ∑_{n''∣a^∞, n''≤2N} (|a|n'')^{θ/2}
  (∑_i w_i |∑_{n∼N/n'', (n,a)=1} b_{nn''} u_{n''}(n) F_i(n)|²)^{1/2}`. -/
def ABLAvgBoundAt {ι : Type} (θ ε Cε : ℝ) (r s : ℕ) (a : ℤ) (N : ℝ) (b : ℕ → ℂ)
    (u : ℕ → ℕ → ℂ) (w : ι → ℝ) (F : ι → ℤ → ℂ) : Prop :=
  (∀ n'' ∈ smoothDivisors a (2 * N),
      Summable (fun i => w i * ‖ablPieceTw a N b (F i) (u n'') n''‖ ^ 2)) →
    Summable (fun i => w i * ‖ablLeft a N b (F i)‖ ^ 2) ∧
    Real.sqrt (∑' i, w i * ‖ablLeft a N b (F i)‖ ^ 2) ≤
      Cε * (|(a : ℝ)| * N * r * s) ^ ε *
        ∑ n'' ∈ smoothDivisors a (2 * N), (|(a : ℝ)| * n'') ^ (θ / 2) *
          Real.sqrt (∑' i, w i * ‖ablPieceTw a N b (F i) (u n'') n''‖ ^ 2)

/-- `1`-bounded twist family. -/
def TwistBounded (u : ℕ → ℕ → ℂ) : Prop := ∀ n'' n, ‖u n'' n‖ ≤ 1

/-- **External hypothesis 3: the Assing–Blomer–Li factorization** (Lichtman Lemma 9.6).

Source: E. Assing, V. Blomer, J. Li, *Uniform Titchmarsh divisor problems*,
Advances in Mathematics 393 (2021) 108076, DOI 10.1016/j.aim.2021.108076
(arXiv:2005.13915), Lemma 3.1 and Lemma 3.2 with (3.7) (`refs/abl.pdf` pp. 8–10), with
`q = 1`, so `Q = rs = Q₁`, `Q₂ = 1`, `K = 1`.  Accepted as a hypothesis by user decision
(wave 4); no Hecke theory is built.  Exponent `θ/2` with `θ = 7/32` (ABL's `(an₂)^{2θ}` on the
squared quantity with ABL's `θ = 7/64`; Lichtman's eq. (10.6) writes `θ`, a typo by user
decision, wave 4).

**Wave 10 restatement** (hypaudit, HYPOTHESIS_AUDIT.md §6).  Lichtman's "rephrasing" of ABL
dropped two things and the earlier Lean statement copied it; it was refuted for every `D`
satisfying `KuznetsovHyp.petersson` (`S₆(Γ₀(3))`, `r = 3`, `s = 1`, `a = 2`, `N = 5/2`,
`scripts_hypaudit/abl_counterexample.py`, re-run by yuju).  Restored from ABL:
* ABL Lemma 3.1: at the cusp `1/s` the coefficients are multiplicative only up to the additive
  twist `e(∓(nm − Km)s̄/(Q/s))`.  Lemma 3.2 therefore bounds the left side by pieces with the
  twisted sequence `a*_n = δ_{(n,a)=1} a_{nn₂} e(±n(an₂ − 1)s̄/r)` ((3.7), `K = q = 1`).  Here the
  twist is existential: `u n''` with `|u n'' n| ≤ 1`, chosen per `(a, N, b, r, s)` and `n''`
  *before* the spectral weights and independent of the spectral index (ABL's twist depends only
  on `a, n₂, r, s` and the sign).  Existence and `≤ 1` make this weaker than ABL.
* ABL §3.2 assumes `(a, rs) = 1` (`b_{n,r,s} = 0` unless `(rs, a) = 1`); added as
  `Int.gcd a (r * s) = 1`.

Averaged form (wave 6, review R1): ABL/Lichtman state the bound for each element of a
*specific* orthonormal basis adapted to newforms; the per-element form is false for other
admissible bases.  It is stated for weights depending only on the spectral parameter
(`w(κ_j)` for Maass forms, `w(k)` for weight `k`) and, for Eisenstein series, pointwise in `r`
after summing over the cusps `𝔠` (with one twist for all `r`).  These sums are invariant
under unitary changes of basis inside each eigenspace, so they follow from ABL's bound for
ABL's basis by Minkowski's inequality.  Further modelling choices: an `ε`-loss `(|a|Nrs)^ε`
(only weakens); `n'' ≪ N` read as `n'' ≤ 2N`; the sum over `n''` outside the square root
(weaker than ABL's sum inside); holomorphic coefficients normalized as `n^{-(k-1)/2} ψ_{jk}(𝔞,n)`
for `n ≥ 1` and `0` for `n ≤ 0`.  Not a consequence of `KuznetsovHyp`. -/
structure ABLFactorizationHyp (D : SpectralFamily) : Prop where
  maass : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → Nat.Coprime r s →
    ∀ a : ℤ, a ≠ 0 → Int.gcd a ((r : ℤ) * s) = 1 → ∀ N : ℝ, 1 / 2 ≤ N → ∀ b : ℕ → ℂ,
    ∃ u : ℕ → ℕ → ℂ, TwistBounded u ∧ ∀ w : ℂ → ℝ, (∀ z, 0 ≤ w z) →
      ABLAvgBoundAt (7 / 32) ε Cε r s a N b u (fun j => w ((D (r * s)).κ j))
        (fun j n => (D (r * s)).ρ j (sigmaCusp r s) n)
  holo : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → Nat.Coprime r s →
    ∀ a : ℤ, a ≠ 0 → Int.gcd a ((r : ℤ) * s) = 1 → ∀ N : ℝ, 1 / 2 ≤ N → ∀ b : ℕ → ℂ,
    ∃ u : ℕ → ℕ → ℂ, TwistBounded u ∧ ∀ w : ℕ → ℝ, (∀ k, 0 ≤ w k) →
      ABLAvgBoundAt (7 / 32) ε Cε r s a N b u
        (fun p : (Σ k : ℕ, Fin ((D (r * s)).holoDim k)) => w p.1)
        (fun p n => if n ≤ 0 then 0 else
          ((n : ℂ) ^ (-(((p.1 : ℂ) - 1) / 2)) * (D (r * s)).ψ p.1 p.2 (sigmaCusp r s) n))
  eis : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → Nat.Coprime r s →
    ∀ a : ℤ, a ≠ 0 → Int.gcd a ((r : ℤ) * s) = 1 → ∀ N : ℝ, 1 / 2 ≤ N → ∀ b : ℕ → ℂ,
    ∃ u : ℕ → ℕ → ℂ, TwistBounded u ∧ ∀ t : ℝ,
      ABLAvgBoundAt (7 / 32) ε Cε r s a N b u (fun _ : (D (r * s)).CuspIdx => (1 : ℝ))
        (fun c n => (D (r * s)).eis c (sigmaCusp r s) n t)

/-! ## Lichtman, Theorem 1.8 -/

/-- Support condition of Theorem 1.8: `b_{n,r,s}` supported in
`(0,N] × (R,2R] × (S,2S]`. -/
def QuintSupport (N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∀ n r s, b n r s ≠ 0 →
    0 < n ∧ (n : ℝ) ≤ N ∧ R < r ∧ (r : ℝ) ≤ 2 * R ∧ S < s ∧ (s : ℝ) ≤ 2 * S

/-- Coprimality support of Theorem 1.8 (wave 10): `b_{n,r,s} = 0` unless `(a, rs) = 1`.
ABL §3.2 assume exactly this ("`b_{n,r,s} = 0` unless `(rs, a) = 1`") before Lemma 3.2, and
`ABLFactorizationHyp` now carries `(a, rs) = 1`.  Lichtman states Thm 1.8 for all `b`; the
general case needs ABL's §3.1 reduction, which V7 does not use: in Lemma 5.1 the coefficients
`tCoef` vanish unless `(s₁s₂, a) = 1`, with `s = 1`. -/
def QuintCoprime (a : ℤ) (b : ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∀ n r s, b n r s ≠ 0 → Int.gcd a ((r : ℤ) * s) = 1

/-- Partial derivative in the coordinate `i` of a function on `ℝ⁵`. -/
def pd5 (i : Fin 5) (g : (Fin 5 → ℝ) → ℂ) : (Fin 5 → ℝ) → ℂ :=
  fun x => fderiv ℝ g x (Pi.single i 1)

/-- Mixed partial derivative `∂^{ν₁+⋯+ν₅} g / ∂c^{ν₁} ∂d^{ν₂} ∂n^{ν₃} ∂r^{ν₄} ∂s^{ν₅}`. -/
def mixedPartial (ν : Fin 5 → ℕ) (g : (Fin 5 → ℝ) → ℂ) : (Fin 5 → ℝ) → ℂ :=
  (pd5 0)^[ν 0] ((pd5 1)^[ν 1] ((pd5 2)^[ν 2] ((pd5 3)^[ν 3] ((pd5 4)^[ν 4] g))))

/-- Weight condition of Theorem 1.8.  `g` is smooth with compact support inside
`(C,2C] × (D,2D] × ℝ³_{>0}` (smoothness on `ℝ⁵_{>0}` is the same as on `ℝ⁵` because the
support is compact inside the open orthant), and
`|∂^ν g(c,d,n,r,s)| ≤ B ν · (c^{-ν₁} d^{-ν₂} n^{-ν₃} r^{-ν₄} s^{-ν₅})^{1-ε₀}` on `ℝ⁵_{>0}`.
`B` records the implied constants `≪_ν`. -/
def Thm18Weight (C D ε0 : ℝ) (B : (Fin 5 → ℕ) → ℝ) (g : (Fin 5 → ℝ) → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
  tsupport g ⊆ {x | C < x 0 ∧ x 0 ≤ 2 * C ∧ D < x 1 ∧ x 1 ≤ 2 * D ∧
    0 < x 2 ∧ 0 < x 3 ∧ 0 < x 4} ∧
  ∀ (ν : Fin 5 → ℕ) (x : Fin 5 → ℝ), (∀ i, 0 < x i) →
    ‖mixedPartial ν g x‖ ≤ B ν * (∏ i, x i ^ (-(ν i : ℝ))) ^ (1 - ε0)

/-- Inverse of `u` modulo `m`, as a natural number in `[0, m)` (`0` if not a unit). -/
def invMod (u m : ℕ) : ℕ := ((u : ZMod m)⁻¹).val

/-- The quintilinear sum on the left of Lichtman (1.8):
`∑_{r∼R, s∼S, (r,s)=1} ∑_{0<n≤N} b_{n,r,s} ∑_{c≡c₀, d≡d₀ (q₀), (q₀rd, sc)=1}
  g(c,d,n,r,s) e(an \overline{rd}/(sc))`, `\overline{rd}` the inverse of `rd` mod `sc`.
The ranges `1 ≤ c ≤ 2C`, `1 ≤ d ≤ 2D` contain the support of `g`. -/
def quintSum (a : ℤ) (q0 c0 d0 : ℕ) (C D N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ)
    (g : (Fin 5 → ℝ) → ℂ) : ℂ :=
  ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, b n r s *
      ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => c % q0 = c0 % q0),
        ∑ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter
            (fun d => d % q0 = d0 % q0 ∧ Nat.Coprime (q0 * r * d) (s * c)),
          g ![(c : ℝ), d, n, r, s] *
            eAdd ((a : ℝ) * n * (invMod (r * d) (s * c) : ℝ) / ((s : ℝ) * c))

/-- `‖b̃(n'')‖₂² = ∑_{n,r,s} |b_{nn'',r,s}|²` (ranges contain the support).
`‖b‖₂² = bTildeNormSq b N R S 1`. -/
def bTildeNormSq (b : ℕ → ℕ → ℕ → ℂ) (N R S : ℝ) (n'' : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ∑ r ∈ Finset.Icc 1 ⌊2 * R⌋₊, ∑ s ∈ Finset.Icc 1 ⌊2 * S⌋₊,
    ‖b (n * n'') r s‖ ^ 2

/-- `𝒥²` of Lichtman (1.9), with `|a|` in place of `a`:
`q₀ ∑_{n''∣a^∞, n''≤2N} (|a|n'')^θ (CS(N/n''+RS)(C+DR) + |a|NRS) ‖b̃(n'')‖²
 + (CS(CD√R)^{2θ}(N+RS)^{1-θ}(C+DR)^{1-2θ} + D²NR) ‖b‖²`. -/
def lichtmanJsq (θ : ℝ) (a : ℤ) (q0 : ℕ) (C D N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ) : ℝ :=
  (q0 : ℝ) * ∑ n'' ∈ smoothDivisors a (2 * N),
      (|(a : ℝ)| * n'') ^ θ *
        (C * S * (N / n'' + R * S) * (C + D * R) + |(a : ℝ)| * N * R * S) *
        bTildeNormSq b N R S n''
  + (C * S * (C * D * Real.sqrt R) ^ (2 * θ) * (N + R * S) ^ (1 - θ) *
        (C + D * R) ^ (1 - 2 * θ) + D ^ 2 * N * R) * bTildeNormSq b N R S 1

/-- `g` is a product of one-variable factors, `g(c,d,n,r,s) = ∏ᵢ φᵢ(xᵢ)`.  This is the only
kind of weight V7 feeds into Theorem 1.8 (Lichtman §5 / sinb `lWeight = prodFun …`), and it
makes the separation of variables in the proof of Theorem 10.2 one-dimensional (wave 8
specialization, see notes/yuju.md). -/
def IsProdWeight (g : (Fin 5 → ℝ) → ℂ) : Prop :=
  ∃ φ : Fin 5 → ℝ → ℂ, ∀ x, g x = ∏ i, φ i (x i)

/-- **Lichtman, Theorem 1.8**, with exceptional exponent `θ`.

For `C,D,N,R ≥ 1`, `S ≥ 1/2` (so that `s = 1` is allowed: Lichtman §5 applies the theorem
with `S → 1`, i.e. `s = 1`; change request sinb, wave 6), `q₀,c₀,d₀ ∈ ℕ` with `(c₀d₀,q₀) = 1`, `b` supported in
`(0,N] × (R,2R] × (S,2S]`, `g` as in `Thm18Weight` and every `a ∈ ℤ ∖ {0}`:
`|quintSum| ≤ C_{ε,ε₀,B} (|a|q₀CDNRS)^{ε + K₀ε₀} q₀^{3/2} 𝒥`.

Modelling choices:
* `O(ε₀)` in the exponent is `K₀ ε₀` with an absolute constant `K₀ ≥ 0`, chosen before
  `ε, ε₀`.
* "some small fixed `ε₀ > 0`" is stated for every `ε₀ > 0`.  This is equivalent: for
  `ε₀ ≥ 1/K₀` the claim follows from the trivial bound
  `|quintSum| ≤ 8 B(0) C S^{1/2} · D (NR)^{1/2} ‖b‖ ≤ 8 B(0) (CS) 𝒥`.
* The implied constant depends on `ε`, `ε₀` and the derivative constants `B`
  (Lichtman writes `≪_{ε,ε₀}`, the `B`-dependence being implicit).
* `a` enters `𝒥` and the `ε`-power through `|a|` (Lichtman writes `a`, `a ∈ ℤ_{≠0}`).
* `q₀ ≥ 1` (Lichtman: `q₀ ∈ ℕ`).
* `b` supported on `(a, rs) = 1` (`QuintCoprime`, wave 10; see there). -/
def LichtmanThm18At (θ : ℝ) : Prop :=
  ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ ε : ℝ, 0 < ε → ∀ ε0 : ℝ, 0 < ε0 → ∀ B : (Fin 5 → ℕ) → ℝ,
    ∃ Cst : ℝ, ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
    ∀ q0 c0 d0 : ℕ, 0 < q0 → Nat.Coprime (c0 * d0) q0 →
    ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
    ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 B g →
    ∀ a : ℤ, a ≠ 0 → QuintCoprime a b →
      ‖quintSum a q0 c0 d0 C D N R S b g‖ ≤
        Cst * (|(a : ℝ)| * q0 * C * D * N * R * S) ^ (ε + K0 * ε0) *
          (q0 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq θ a q0 C D N R S b)

/-- Theorem 1.8 with `q₀ = 1` (then `c₀, d₀` are irrelevant; we take `c₀ = d₀ = 0`).
This is the case proved in Lichtman §§9–10 and used in Lichtman §5. -/
def LichtmanThm18Q1At (θ : ℝ) : Prop :=
  ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ ε : ℝ, 0 < ε → ∀ ε0 : ℝ, 0 < ε0 → ∀ B : (Fin 5 → ℕ) → ℝ,
    ∃ Cst : ℝ, ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
    ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
    ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 B g → IsProdWeight g →
    ∀ a : ℤ, a ≠ 0 → QuintCoprime a b →
      ‖quintSum a 1 0 0 C D N R S b g‖ ≤
        Cst * (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (ε + K0 * ε0) *
          ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq θ a 1 C D N R S b)

/-- Lichtman Theorem 1.8 with the Kim–Sarnak exponent `θ = 7/32`. -/
def LichtmanThm18 : Prop := LichtmanThm18At (7 / 32)

/-- Lichtman Theorem 1.8, `q₀ = 1`, `θ = 7/32`. -/
def LichtmanThm18Q1 : Prop := LichtmanThm18Q1At (7 / 32)

theorem LichtmanThm18At.toQ1 {θ : ℝ} (h : LichtmanThm18At θ) : LichtmanThm18Q1At θ := by
  obtain ⟨K0, hK0, h⟩ := h
  refine ⟨K0, hK0, fun ε hε ε0 hε0 B => ?_⟩
  obtain ⟨Cst, hC⟩ := h ε hε ε0 hε0 B
  exact ⟨Cst, fun C D N R S hC1 hD1 hN1 hR1 hS1 b hb g hg _ a ha hab =>
    hC C D N R S hC1 hD1 hN1 hR1 hS1 1 0 0 one_pos (Nat.coprime_one_right _) b hb g hg a ha hab⟩

theorem LichtmanThm18.toQ1 (h : LichtmanThm18) : LichtmanThm18Q1 :=
  LichtmanThm18At.toQ1 h

end Goldbach1745928.V7.Spectral
