import Goldbach1745928.SieveCarrier
import Goldbach1745928.Normalization
import Goldbach1745928.ModulusFactorization
import Goldbach1745928.SieveSupport
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# V7 §3: the published statement of Lemma `lem:marked-transfer`

This file only contains definitions.  It fixes the interface `MarkedTransfer`
consumed by §4 (four-mark upper bound) and §5 (signed weight).

Conventions (V7 §3.3 and §3.10).
* An original product box of rank `k` is a family of prime tuples
  `(p₁,…,p_k)`, `p_i ∈ [lo_i, hi_i)`, with `[lo_i, hi_i) ⊂ [P_i, 2P_i]`,
  `P_i ≥ N^κ`, `x = ∏ P_i ≥ N/(log N)^B`, and every product `< N`.
  Tuples are counted, not product values.  The original prime sequence
  `𝒜 = {N - p}` is covered by rank-one boxes.
* A marked count fixes `r` strictly decreasing primes `ℓ₁ > ⋯ > ℓ_r` of
  `𝒫_N = allowedPrimes N` with exponent vector `t = (log ℓ_i / log N)_i ∈ D`,
  requires `∏ ℓ_i ∣ N - ∏ p_j`, and sifts `N - ∏ p_j` by the primes of `𝒫_N`
  below `N^{z(t)}`.
* `F`, `f` are the *normalized* linear sieve functions `𝓕 = F/(2e^γ)`,
  `𝔣 = f/(2e^γ)` of V7 §2, characterized by `SieveProfiles`.
* Levels are logarithmic exponents with respect to `N`.  Admissibility of a
  physical level means: every modulus in the support (marks followed by an
  ordinary residual Rosser list) has an actual Lichtman factorization (6.3),
  with a fixed margin `δ`, for every first bilinear scale `u ∈ [3δ, 1/3+δ/4]`
  (V7 §3.2); or, on rank-one boxes (the original prime sequence), the level is
  at most `1/2 - δ` (Bombieri–Vinogradov for designated below-half terms).
  Lemmas turning the caps `v`, `V`, `v(s_I)` of §3.2 into `LegalLevel` are
  provided separately in `Goldbach1745928/V7/Transfer/Factorization.lean`.
-/

open Finset MeasureTheory Filter
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-! ## Linear sieve functions -/

/-- The normalized linear sieve functions `𝓕 = F/(2e^γ)`, `𝔣 = f/(2e^γ)`:
`s𝓕(s) = 1` on `[1,3]`, `𝔣 = 0` for `s ≤ 2`, `(s𝓕)' = 𝔣(s-1)` for `s > 3`,
`(s𝔣)' = 𝓕(s-1)` for `s > 2`, together with the continuity making the
solution unique on `[1,∞)`. -/
structure SieveProfiles (F f : ℝ → ℝ) : Prop where
  upper_init : ∀ s, 1 ≤ s → s ≤ 3 → s * F s = 1
  lower_init : ∀ s, s ≤ 2 → f s = 0
  upper_cont : ContinuousOn F (Set.Ici 1)
  lower_cont : Continuous f
  upper_deriv : ∀ s, 3 < s → HasDerivAt (fun u => u * F u) (f (s - 1)) s
  lower_deriv : ∀ s, 2 < s → HasDerivAt (fun u => u * f u) (F (s - 1)) s

/-! ## Factorization admissibility of a level -/

/-- Lichtman (6.3) in logarithmic coordinates with margin `δ` and residue
exponent `1 + δ`, for every first bilinear scale `u ∈ [3δ, 1/3 + δ/4]`
(`A₀ = U x^{-δ}`): the exponent list `ts` of an ordered modulus is a
permutation of three groups `a ++ b ++ c` whose sums satisfy (6.3). -/
def Factorable (δ : ℝ) (ts : List ℝ) : Prop :=
  ∀ u : ℝ, 3 * δ ≤ u → u ≤ 1 / 3 + δ / 4 →
    ∃ a b c : List ℝ, ts.Perm (a ++ b ++ c) ∧
      ModulusFactorization.FactorBounds δ (1 + δ) (u - δ) a.sum b.sum c.sum

/-- The ordinary residual Rosser support at residual level `cap`: odd-rank cube
tests for the upper weight; even-rank cube tests and the first square test for
the lower weight. -/
def ResidualSupport (upper : Bool) (cap : ℝ) (e : List ℝ) : Prop :=
  if upper then ModulusFactorization.CubeTests id true cap e
  else ModulusFactorization.CubeTests id false cap e ∧ ∀ y tl, e = y :: tl → 2 * y ≤ cap

/-- A physical level `L` is admissible with margin `δ` for the marks `t`, the
residual cutoff `z`, the direction `upper`, on boxes of rank `k`. -/
def LegalLevel (δ : ℝ) (k : ℕ) (upper : Bool) (L : ℝ) (t : List ℝ) (z : ℝ) : Prop :=
  L ≤ 3 / 5 - δ ∧
    ((k = 1 ∧ L ≤ 1 / 2 - δ) ∨
      ∀ e : List ℝ, e.Pairwise (· > ·) → (∀ y ∈ e, 0 < y ∧ y < z) →
        ResidualSupport upper (L - t.sum) e → Factorable δ (t ++ e))

/-! ## Product boxes and marked sifted counts -/

/-- An original product box of rank `k`: the prime tuples with `p_i ∈ [lo_i, hi_i)`. -/
structure Box (k : ℕ) where
  lo : Fin k → ℕ
  hi : Fin k → ℕ

/-- The prime tuples of a box (counted as tuples). -/
noncomputable def Box.tuples {k : ℕ} (b : Box k) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i => (Finset.Ico (b.lo i) (b.hi i)).filter Nat.Prime

/-- `X = |𝓑|`. -/
noncomputable def Box.card {k : ℕ} (b : Box k) : ℝ := (b.tuples.card : ℝ)

/-- V7 §3.3: `[lo_i,hi_i) ⊂ [P_i, 2P_i]` with `P_i ≥ N^κ`, rank `1 ≤ k ≤ 11`,
product scale `x = ∏ P_i ≥ N/(log N)^B`, and every product below `N`. -/
def Box.Admissible {k : ℕ} (κ B : ℝ) (N : ℕ) (b : Box k) : Prop :=
  1 ≤ k ∧ k ≤ 11 ∧
    ∃ P : Fin k → ℝ, (∀ i, (N : ℝ) ^ κ ≤ P i ∧ P i ≤ b.lo i ∧ (b.hi i : ℝ) ≤ 2 * P i + 1) ∧
      (N : ℝ) / Real.log N ^ B ≤ ∏ i, P i ∧
      ∀ p ∈ b.tuples, ∏ i, p i < N

/-- The exponent vector `(log ℓ_i / log N)_i`. -/
noncomputable def expVec {r : ℕ} (N : ℕ) (ℓ : Fin r → ℕ) : Fin r → ℝ :=
  fun i => Real.log (ℓ i) / Real.log N

/-- Strictly decreasing mark tuples of primes of `𝒫_N` with exponents in `D`. -/
noncomputable def markTuples {r : ℕ} (N : ℕ) (D : Set (Fin r → ℝ)) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => allowedPrimes N).filter
    fun ℓ => StrictAnti ℓ ∧ expVec N ℓ ∈ D

/-- The marked sifted count of a box:
`∑_{ℓ} #{p ∈ 𝓑 : ∏ℓ_i ∣ N - ∏p_j, (N - ∏p_j, P_N(N^{z(t)})) = 1}`. -/
noncomputable def markedSifted {k r : ℕ} (N : ℕ) (b : Box k) (D : Set (Fin r → ℝ))
    (z : (Fin r → ℝ) → ℝ) : ℝ :=
  ∑ ℓ ∈ markTuples N D, ∑ p ∈ b.tuples,
    if (∏ i, ℓ i) ∣ N - ∏ j, p j ∧
        Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ z (expVec N ℓ)) (N - ∏ j, p j)
    then (1 : ℝ) else 0

/-- The normalized density (M): `4 ∫_D Φ((T - Σt)/z) / (z ∏ t_i) dt`, with
`Φ = 𝓕` for upper and `Φ = 𝔣` for lower bounds.  For `r = 0` the integral is
over the one-point space and equals `4 Φ(T/z)/z` (unmarked root). -/
noncomputable def markedDensity {r : ℕ} (Φ : ℝ → ℝ) (D : Set (Fin r → ℝ))
    (z T : (Fin r → ℝ) → ℝ) : ℝ :=
  4 * ∫ t in D, Φ ((T t - ∑ i, t i) / z t) / (z t * ∏ i, t i)

/-! ## Marked domains and caps -/

/-- The data of a marked term: domain `D` of `r` marked exponents, residual
cutoff `z`, limiting cap `T`, and the closed null set `W` of activation walls
and strip boundaries (V7 Lemma `lem:cap-walls`). -/
structure MarkedTerm (r : ℕ) where
  D : Set (Fin r → ℝ)
  z : (Fin r → ℝ) → ℝ
  T : (Fin r → ℝ) → ℝ
  W : Set (Fin r → ℝ)

/-- Hypotheses of `lem:marked-transfer` common to both directions, at lower
exponent bound `h > 0`.  `D` is measurable with null frontier (as for
piecewise-affine domains) and consists of strictly decreasing vectors with
entries in `[h, 1]`; `h ≤ z ≤ t_r`; `T < 3/5`; `z` and `T` are continuous off
the closed null wall set `W`. -/
structure MarkedTerm.Regular {r : ℕ} (m : MarkedTerm r) (h : ℝ) : Prop where
  h_pos : 0 < h
  measurable : MeasurableSet m.D
  frontier_null : volume (frontier m.D) = 0
  mem : ∀ t ∈ m.D, StrictAnti t ∧ ∀ i, h ≤ t i ∧ t i ≤ 1
  cutoff : ∀ t ∈ m.D, h ≤ m.z t ∧ ∀ i, m.z t ≤ t i
  cap_lt : ∀ t ∈ m.D, m.T t < 3 / 5
  walls_closed : IsClosed m.W
  walls_null : volume m.W = 0
  z_cont : ContinuousOn m.z (m.D \ m.W)
  T_cont : ContinuousOn m.T (m.D \ m.W)

/-- Physical levels arbitrarily close to `T` from below are admissible, locally
uniformly, at every point off the walls where `active` holds, for every
sufficiently small margin `δ` (`Factorable δ` is not monotone in `δ`, so the
margin is quantified universally below a threshold `δ₀`).  Legality holds on a
full neighbourhood `O` of `t` (marks off `D` allowed) with residual cutoff
`z t + δ₀` (base point plus slack): the box corners of a lower sieve give marks
slightly outside `D` and residual cutoffs slightly above `z t`.  The slack is the
threshold `δ₀`, not `λ`: a slack `λ` for every `λ > 0` is not monotone in `λ`
(raising the cutoff is not free) and fails for the `w`-caps at large `λ`; slack
`δ₀` is implied by slack `λ` and can be shrunk.  Used by `MarkedTerm.LowerHyp`.
(Interface change requested by sowon2, 2026-12-01.) -/
def MarkedTerm.LocallyLegal {r : ℕ} (m : MarkedTerm r) (k : ℕ) (upper : Bool)
    (active : (Fin r → ℝ) → Prop) : Prop :=
  ∀ t ∈ m.D \ m.W, active t → ∀ lam > 0, ∃ δ₀ > 0, ∃ O ∈ nhds t,
    ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t' ∈ O,
      LegalLevel δ k upper (m.T t - lam) (List.ofFn t') (m.z t + δ₀)

/-- Hypotheses for an upper bound on rank-`k` boxes: residual parameter
`s > 1` with a uniform margin; legal levels near `T` off the walls, on a full
neighbourhood of each point of `D` (not only on `D`: an upper certificate covers
every mark of `D` by cells whose upper corners may lie slightly outside `D`; the cap
rules of V7 are strict inequalities, hence open); and a fallback level on the whole
domain, legal within a uniform radius `c` for every margin `δ ≤ c`, with residual
parameter above `1` (used on the removed strips). Residual cutoffs are taken at the
base point. (Interface change 2026-12-01, requested by sowon2.) -/
structure MarkedTerm.UpperHyp {r : ℕ} (m : MarkedTerm r) (k : ℕ) : Prop where
  param : ∃ c > 0, ∀ t ∈ m.D, (1 + c) * m.z t ≤ m.T t - ∑ i, t i
  legal : ∀ t ∈ m.D \ m.W, ∀ lam > 0, ∃ δ₀ > 0, ∃ O ∈ nhds t,
    ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t' ∈ O,
      LegalLevel δ k true (m.T t - lam) (List.ofFn t') (m.z t - lam)
  fallback : ∃ Tfb : (Fin r → ℝ) → ℝ, ∃ c > 0,
    ∀ t ∈ m.D, (1 + c) * m.z t ≤ Tfb t - ∑ i, t i ∧
      ∀ t', dist t' t < c → ∀ δ, 0 < δ → δ ≤ c →
        LegalLevel δ k true (Tfb t) (List.ofFn t') (m.z t / 2)

/-- Hypotheses for a lower bound on rank-`k` boxes: legal levels near `T` off
the walls wherever the residual parameter exceeds `2`.  Elsewhere `𝔣 = 0` and
the trivial lower bound is used. -/
structure MarkedTerm.LowerHyp {r : ℕ} (m : MarkedTerm r) (k : ℕ) : Prop where
  legal : m.LocallyLegal k false fun t => 2 * m.z t < m.T t - ∑ i, t i

/-! ## Lemma `lem:marked-transfer` -/

/-- Upper half of V7 Lemma `lem:marked-transfer`, for a given profile `F = 𝓕`:
for fixed `κ, B, k, h` and a regular upper marked term, every `η > 0` and every
polylogarithmic family of admissible rank-`k` boxes satisfy
`∑ S_mark ≤ ∑ (I⁺ + η) C(N) X / log N + η H_N` for all large even `N`. -/
def MarkedTransferUpper (F : ℝ → ℝ) : Prop :=
  ∀ (κ B h : ℝ) (k r : ℕ) (m : MarkedTerm r), 0 < κ → 0 < B →
    m.Regular h → m.UpperHyp k →
    ∀ C η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∀ bs : List (Box k), (bs.length : ℝ) ≤ Real.log N ^ C →
        (∀ b ∈ bs, b.Admissible κ B N) →
        (bs.map fun b => markedSifted N b m.D m.z).sum ≤
          (bs.map fun b => (markedDensity F m.D m.z m.T + η) *
            singularFactor N * b.card / Real.log N).sum + η * H N

/-- Lower half of V7 Lemma `lem:marked-transfer`, for a given profile `f = 𝔣`. -/
def MarkedTransferLower (f : ℝ → ℝ) : Prop :=
  ∀ (κ B h : ℝ) (k r : ℕ) (m : MarkedTerm r), 0 < κ → 0 < B →
    m.Regular h → m.LowerHyp k →
    ∀ C η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∀ bs : List (Box k), (bs.length : ℝ) ≤ Real.log N ^ C →
        (∀ b ∈ bs, b.Admissible κ B N) →
        (bs.map fun b => (markedDensity f m.D m.z m.T - η) *
            singularFactor N * b.card / Real.log N).sum - η * H N ≤
          (bs.map fun b => markedSifted N b m.D m.z).sum

/-- V7 Lemma `lem:marked-transfer`: the one-sided limiting bounds (M) for marked
sieve counts on original product boxes, for the normalized linear sieve
functions. -/
def MarkedTransfer : Prop :=
  ∀ F f : ℝ → ℝ, SieveProfiles F f → MarkedTransferUpper F ∧ MarkedTransferLower f

end Goldbach1745928.V7.Transfer
