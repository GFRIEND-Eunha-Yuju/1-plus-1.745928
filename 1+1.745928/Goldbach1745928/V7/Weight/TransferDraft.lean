import Goldbach1745928.RoughSquareRemoval
import MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayFunctions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Local draft of V7 `lem:marked-transfer` for the original prime sequence

Placeholder consumed by `Goldbach1745928.V7.Weight.*` until member sowon publishes
`Goldbach1745928.V7.Transfer.Statement.MarkedTransfer`. Only the original prime
sequence `𝒜 = {N - p : p < N, p ∤ N}` (rank-one original box) is needed in §5.

Conventions follow V7 §3.6, eq. (M): marks `t₀ > t₁ > ⋯ > t_{r-1}` (Lean indices from 0),
residual cutoff exponent `z(t)`, limiting cap `T(t)`, residual parameter
`s = (T - Σ tᵢ)/z`, normalized profiles `𝓕 = F/(2e^γ)`, `𝒻 = f/(2e^γ)`.
-/

namespace Goldbach1745928.V7.Weight

open Finset MeasureTheory
open scoped Classical

/-! ## Limiting caps of V7 §3.2 (at `a_R = 1`) -/

/-- `v(t) = min((1+t)/2, (32-34t)/39, 57/64 - 3t/2)`. -/
noncomputable def capV1 (t : ℝ) : ℝ :=
  min (min ((1 + t) / 2) ((32 - 34 * t) / 39)) (57 / 64 - 3 * t / 2)

/-- `ψ(A,B) = A·1_{A ≥ B}`. -/
noncomputable def psi (A B : ℝ) : ℝ := if B ≤ A then A else 0

/-- `w(x,y,z) = ψ(min((66-34z)/107, 153/256 - 3z/8, 1-2y), (1+x)/2)`. -/
noncomputable def capW (x y z : ℝ) : ℝ :=
  psi (min (min ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)) (1 - 2 * y)) ((1 + x) / 2)

/-- Lichtman (6.4) three-variable cap `V(x,y,z)`. -/
noncomputable def capV3 (x y z : ℝ) : ℝ :=
  max (max (max (capV1 x) (capV1 y)) (max (capV1 (x + y)) (capV1 (x + y + z))))
    (max (max (capW x y z) (capW x z y))
      (max (psi (capV1 (x + z)) (x + 2 * y + z)) (psi (capV1 (y + z)) (2 * x + y + z))))

/-- `μ = 25/128`, the threshold for the three-variable alternative. -/
noncomputable def mu : ℝ := 25 / 128

/-! ## Normalized linear-sieve profiles -/

/-- The paper's `𝓕 = F/(2e^γ)` (so `s𝓕(s) = 1` for `0 < s ≤ 3`). -/
noncomputable def profileUpper (s : ℝ) : ℝ :=
  MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F s / (2 * Real.exp Real.eulerMascheroniConstant)

/-- The paper's `𝒻 = f/(2e^γ)` (so `𝒻(s) = 0` for `s ≤ 2`). -/
noncomputable def profileLower (s : ℝ) : ℝ :=
  MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f s / (2 * Real.exp Real.eulerMascheroniConstant)

/-! ## Marked counts of the original prime sequence -/

/-- Logarithmic exponents `tᵢ = log ℓᵢ / log N` of a mark tuple. -/
noncomputable def expo {r : ℕ} (N : ℕ) (ℓ : Fin r → ℕ) : Fin r → ℝ :=
  fun i => Real.log (ℓ i) / Real.log N

/-- Strictly decreasing tuples of sieve primes `ℓ ∈ 𝒫_N` with exponent vector in `D`. -/
noncomputable def markTuples (N r : ℕ) (D : Set (Fin r → ℝ)) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => allowedPrimes N).filter fun ℓ =>
    StrictAnti ℓ ∧ expo N ℓ ∈ D

/-- `∑_{ℓ} S(𝒜_ℓ, N^{z(t)})`: pairs `(p, ℓ)` with `∏ ℓᵢ ∣ N - p` and `N - p`
free of sieve primes below `N^{z(t)}`. -/
noncomputable def markedCount (N r : ℕ) (D : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) : ℕ :=
  ∑ p ∈ primeInputs N, ((markTuples N r D).filter fun ℓ =>
    (∏ i, ℓ i) ∣ N - p ∧
      Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ z (expo N ℓ)) (N - p)).card

/-- The marked count in units of `H_N`. -/
noncomputable def markedNormalized (r : ℕ) (D : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ)
    (N : ℕ) : ℝ :=
  (markedCount N r D z : ℝ) / H N

/-- Residual sieve parameter `s = (T - Σ tᵢ)/z`. -/
noncomputable def residual {r : ℕ} (z T : (Fin r → ℝ) → ℝ) (t : Fin r → ℝ) : ℝ :=
  (T t - ∑ i, t i) / z t

/-- `I⁺` of eq. (M). For `r = 0` this is `4𝓕(T/z)/z` (the volume on `Fin 0 → ℝ` is a
unit Dirac mass). -/
noncomputable def upperDensity {r : ℕ} (D : Set (Fin r → ℝ)) (z T : (Fin r → ℝ) → ℝ) : ℝ :=
  4 * ∫ t in D, profileUpper (residual z T t) / (z t * ∏ i, t i)

/-- `I⁻` of eq. (M); `𝒻 = 0` for `s ≤ 2` gives the zero lower continuation. -/
noncomputable def lowerDensity {r : ℕ} (D : Set (Fin r → ℝ)) (z T : (Fin r → ℝ) → ℝ) : ℝ :=
  4 * ∫ t in D, profileLower (residual z T t) / (z t * ∏ i, t i)

/-! ## Draft legality of a limiting cap (V7 §3.2, §3.4) -/

/-- Explicit mark squares `t₀ + ⋯ + t_{j-1} + 2tⱼ < T`. -/
def MarkSquares {r : ℕ} (t : Fin r → ℝ) (T : ℝ) : Prop :=
  ∀ j : Fin r, (∑ i ∈ univ.filter (· < j), t i) + 2 * t j < T

/-- Subset rule: `T ≤ v(s_I)` with complement tests
`s_I + Σ_{i<j, i∉I} tᵢ + 2tⱼ < T` for `j ∉ I`. With `I = {0}` this is the
one-variable cap `v(t₀)`. -/
def SubsetRule {r : ℕ} (t : Fin r → ℝ) (T : ℝ) : Prop :=
  ∃ I : Finset (Fin r), I.Nonempty ∧ T ≤ capV1 (∑ i ∈ I, t i) ∧
    ∀ j ∉ I, (∑ i ∈ I, t i) + (∑ i ∈ univ.filter (fun i => i < j ∧ i ∉ I), t i) +
      2 * t j < T

/-- Bound for the exponent of the `k`-th largest prime of a modulus whose explicit
prefix is `t` and whose residual primes lie below the cutoff `z`. -/
noncomputable def slotBound {r : ℕ} (t : Fin r → ℝ) (z : ℝ) (k : ℕ) : ℝ :=
  if hk : k < r then t ⟨k, hk⟩ else z

/-- Three-variable alternative: `t₀ < μ` and `T ≤ w(t₀, y, y')` with `y, y'` the bounds
of the second and third prime exponents (marks, or the residual cutoff `z`). The swapped
form `w(t₀, y', y)` of the paper is dominated by this one whenever `y' ≤ y ≤ 1/5`
(`capW_swap_le`), which covers every use in V7 §5. -/
def ThreeVarRule {r : ℕ} (t : Fin r → ℝ) (z T : ℝ) : Prop :=
  ∃ h0 : 0 < r, t ⟨0, h0⟩ < mu ∧ T ≤ capW (t ⟨0, h0⟩) (slotBound t z 1) (slotBound t z 2)

/-- Pointwise limiting legality: either a designated below-half level (BV), or a
Lichtman-admissible level below `3/5` with the explicit mark squares and one of the
factorization rules. -/
def CapLegal {r : ℕ} (t : Fin r → ℝ) (z T : ℝ) : Prop :=
  T ≤ 1 / 2 ∨ (T < 3 / 5 ∧ MarkSquares t T ∧ (SubsetRule t T ∨ ThreeVarRule t z T))

/-- Data of one application of the marked transfer. -/
structure MarkedData (r : ℕ) where
  D : Set (Fin r → ℝ)
  z : (Fin r → ℝ) → ℝ
  T : (Fin r → ℝ) → ℝ
  h : ℝ
  h_pos : 0 < h
  measurableSet_D : MeasurableSet D
  bounded_D : Bornology.IsBounded D
  frontier_null : volume (frontier D) = 0
  measurable_z : Measurable z
  continuousOn_z : ContinuousOn z (closure D)
  /-- piecewise regularity of the cap: continuous off a closed null wall set -/
  walls : ∃ W : Set (Fin r → ℝ), IsClosed W ∧ volume W = 0 ∧ ContinuousOn T (closure D \ W)
  measurable_T : Measurable T
  bounded_T : ∃ C, ∀ t ∈ D, |T t| ≤ C
  decreasing : ∀ t ∈ D, StrictAnti t
  marks_ge : ∀ t ∈ D, ∀ i, h ≤ t i
  marks_le : ∀ t ∈ D, ∀ i, t i ≤ 1
  cutoff_ge : ∀ t ∈ D, h ≤ z t
  cutoff_le : ∀ t ∈ D, ∀ i, z t ≤ t i
  legal : ∀ t ∈ D, CapLegal t (z t) (T t)

/-- Uniform-margin legality of a fallback level `T` (margin `c`): either `T ≤ 1/2 - c` (BV),
or `T + c ≤ 3/5` with the mark squares at `T - c` and either a subset rule with cap margin `c`
(`T + c ≤ v(s_I)`, complement tests at `T - c`) or the three-variable rule with
`c ≤ t₀ ≤ μ - c` and `T + c ≤ w(t₀, y, y')`. It gives `LegalLevel δ` at every mark vector
`t'` with `(r + 2)|t' - t| ≤ c/16`, for every `δ ≤ min (c/16) 10⁻⁵`, uniformly in `t`
(`legalLevel_of_uniformLegal`); the margins on the strict tests make it open in `t`. -/
def UniformLegal {r : ℕ} (c : ℝ) (t : Fin r → ℝ) (z T : ℝ) : Prop :=
  T ≤ 1 / 2 - c ∨ (T + c ≤ 3 / 5 ∧ MarkSquares t (T - c) ∧
    ((∃ I : Finset (Fin r), I.Nonempty ∧ T + c ≤ capV1 (∑ i ∈ I, t i) ∧
      ∀ j ∉ I, (∑ i ∈ I, t i) + (∑ i ∈ univ.filter (fun i => i < j ∧ i ∉ I), t i) +
        2 * t j < T - c) ∨
     (∃ h0 : 0 < r, c ≤ t ⟨0, h0⟩ ∧ t ⟨0, h0⟩ + c ≤ mu ∧
        T + c ≤ capW (t ⟨0, h0⟩) (slotBound t z 1) (slotBound t z 2))))

/-- Hypothesis of the upper half of the draft transfer: residual margin `c` at the cap
and a continuous fallback level `Tfb` with residual margin and uniform legality
(used by the transfer on the removed wall strips). -/
def UpperDraftHyp {r : ℕ} (M : MarkedData r) : Prop :=
  ∃ c > 0, ∃ Tfb : (Fin r → ℝ) → ℝ, ContinuousOn Tfb M.D ∧
    ∀ t ∈ M.D, (1 + c) * M.z t ≤ M.T t - ∑ i, t i ∧ (1 + c) * M.z t ≤ Tfb t - ∑ i, t i ∧
      UniformLegal c t (M.z t) (Tfb t)

/-- The BV fallback `Tfb = 1/2 - c` (previous form of the upper hypothesis). -/
theorem upperDraftHyp_of_bv {r : ℕ} {M : MarkedData r}
    (h : ∃ c > 0, ∀ t ∈ M.D, (1 + c) * M.z t ≤ M.T t - ∑ i, t i ∧
      (1 + c) * M.z t + ∑ i, t i + c ≤ 1 / 2) : UpperDraftHyp M := by
  obtain ⟨c, hc, hct⟩ := h
  refine ⟨c, hc, fun _ => 1 / 2 - c, continuousOn_const, fun t ht => ⟨(hct t ht).1, ?_,
    Or.inl le_rfl⟩⟩
  linarith [(hct t ht).2]

/-- Draft of V7 Lemma `lem:marked-transfer`, original prime sequence only. The upper half
needs a uniform residual margin `s > 1` at the cap and a uniformly legal continuous
fallback level (`UpperDraftHyp`; the BV level `1/2 - c` via `upperDraftHyp_of_bv`). -/
def MarkedTransferDraft : Prop :=
  ∀ (r : ℕ) (M : MarkedData r),
    AsymptoticLower (markedNormalized r M.D M.z) (lowerDensity M.D M.z M.T) ∧
      (UpperDraftHyp M → AsymptoticUpper (markedNormalized r M.D M.z) (upperDensity M.D M.z M.T))

end Goldbach1745928.V7.Weight
