import Goldbach1745928.RefinedBound
import Goldbach1745928.ExactGridManuscript

/-!
# V7 §4: the four-mark upper bound for positive prime products (statement)

Proposition `prop:upper` of V7, in the form used by §6 ("Geometric mass and
correction"): for a fixed rank `2 ≤ d + 1 ≤ 11` (the ranks of §6 and of
`Transfer.Box.Admissible`), a fixed lower exponent `κ > 0` and a
closed set `S` of labelled exponent vectors with every coordinate at least `κ`,
the number of pairs `(p, ℓ)` with `p < N` prime, `ℓ` a labelled tuple of `d + 1`
primes with `ℓ₀ ⋯ ℓ_d = N - p` and `(log ℓᵢ / log N)ᵢ ∈ S`, divided by `H N`,
is asymptotically at most `K` times the limiting simplex mass
`∫_{simplexCoordinates t ∈ S} dt / (t₁ ⋯ t_d (1 - Σ tᵢ))`, with `K = 6.78273257`.

Closedness is the outer-cover form of the §6 transfer: the paper proves the
bound on product boxes and passes to regions through outer covers whose mass
decreases to that of the closed region.
The tuple count is labelled (ordered tuples), so an integer whose prime
factors are spread over a fixed band allocation is counted `∏ vᵢ!` times,
as in the §6 formula for `J`.
-/

open Finset

namespace Goldbach1745928.V7.Upper

open CorrectionGeometry CorrectionGeometry.ExactGrid

/-- Logarithmic exponents `log ℓᵢ / log N` of a labelled prime tuple. -/
noncomputable def exponentVector {k : ℕ} (N : ℕ) (ℓ : Fin k → ℕ) : Fin k → ℝ :=
  fun i => Real.log (ℓ i : ℝ) / Real.log (N : ℝ)

/-- Pairs `(p, ℓ)`: `p < N` prime and `ℓ` a labelled tuple of `k` primes with
product `N - p` and exponent vector in `S`. The factor bound `N + 1` is
automatic since every factor divides `N - p ≤ N`. -/
noncomputable def productTuples (k : ℕ) (S : Set (Fin k → ℝ)) (N : ℕ) :
    Finset (ℕ × (Fin k → ℕ)) := by
  classical
  exact ((range N) ×ˢ (Fintype.piFinset fun _ : Fin k => range (N + 1))).filter
    fun x => x.1.Prime ∧ (∀ i, (x.2 i).Prime) ∧ (∏ i, x.2 i) = N - x.1 ∧
      exponentVector N x.2 ∈ S

/-- The tuple count normalized by `H N = 𝔖(N) N / log² N`. -/
noncomputable def productNormalized (k : ℕ) (S : Set (Fin k → ℝ)) (N : ℕ) : ℝ :=
  (productTuples k S N).card / H N

/-- The limiting mass of §6: the first `d` coordinates are free, the last one
is `1 - Σ tᵢ`, with density `1 / (t₁ ⋯ t_d (1 - Σ tᵢ))`. -/
noncomputable def simplexMass (d : ℕ) (S : Set (Fin (d + 1) → ℝ)) : ℝ :=
  ∫ t in {t : Fin d → ℝ | simplexCoordinates t ∈ S}, reciprocalDensity t

/-- **V7 Proposition `prop:upper`** (four-mark upper bound, `K = 6.78273257`),
in the uniform positive-product form of V7 §6. -/
def FourMarkUpper : Prop :=
  ∀ (d : ℕ), 1 ≤ d ∧ d + 1 ≤ 11 → ∀ (κ : ℝ), 0 < κ → ∀ S : Set (Fin (d + 1) → ℝ), IsClosed S →
    S ⊆ {t | ∀ i, κ ≤ t i} →
      AsymptoticUpper (productNormalized (d + 1) S) (refinedK * simplexMass d S)

end Goldbach1745928.V7.Upper
