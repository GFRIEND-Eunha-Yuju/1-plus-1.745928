import Goldbach1745928.Reduction

/-!
# V7 §6 consumer interface: the shape of Proposition `prop:upper`

Definitions only. This records the form in which V7 §6 ("Geometric mass and
correction") consumes the four-mark upper bound of V7 §4 (Proposition
`prop:upper`, `K = 6.78273257`) for the original product boxes of V7 §3.3
("Realizing the coefficients"), with the normalization of Lemma
`lem:marked-transfer`:

  upper bound `(K + η + o(1)) C(N) X / log N`, `X = |𝓑|` (tuples, with
  multiplicity), plus an additive error whose absolute values sum to
  `o(H_N)` over any polylogarithmic collection of boxes.

`η` and the `o(1)` are merged into one `ε`; the statement quantifies over
every `ε > 0`.
-/

open Finset

namespace Goldbach1745928.V7.Correction

/-- An original product box of rank `k`: prime coordinates in independent
half-open intervals `[lo i, hi i)`. -/
structure ProductBox (k : ℕ) where
  lo : Fin k → ℕ
  hi : Fin k → ℕ

namespace ProductBox

variable {k : ℕ}

/-- The prime tuples of the box. Tuples are counted, not product values. -/
noncomputable def tuples (B : ProductBox k) : Finset (Fin k → ℕ) := by
  classical
  exact (Fintype.piFinset fun i => Finset.Ico (B.lo i) (B.hi i)).filter
    fun q => ∀ i, (q i).Prime

/-- The tuples whose product `m < N` has prime complement `N - m`. -/
noncomputable def primeComplements (N : ℕ) (B : ProductBox k) : Finset (Fin k → ℕ) := by
  classical
  exact B.tuples.filter fun q => (∏ i, q i) < N ∧ (N - ∏ i, q i).Prime

/-- Admissible boxes of V7 §3.3: each interval lies in `[P, 2P]` with
`P ≥ N^κ`, and the product scale satisfies `N / (log N)^β ≤ ∏ P_i < N`. -/
def Admissible (κ β : ℝ) (N : ℕ) (B : ProductBox k) : Prop :=
  (∀ i, (N : ℝ) ^ κ ≤ (B.lo i : ℝ) ∧ B.lo i < B.hi i ∧ B.hi i ≤ 2 * B.lo i) ∧
    (N : ℝ) / Real.log N ^ β ≤ ∏ i, (B.lo i : ℝ) ∧ (∏ i, (B.lo i : ℝ)) < N

end ProductBox

/-- **The shape `FourMarkUpper` must imply.** For each fixed rank
`2 ≤ k ≤ 11`, roughness `κ > 0`, scale exponent `β > 0`, polylog exponent
`A` and tolerance `ε > 0`: for all large even `N` and every collection of at
most `(log N)^A` admissible boxes, the prime complements summed over the
collection are at most `(K + ε) C(N) X / log N + ε H_N`. -/
def PrimeProductBoxUpper (K : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 11 → ∀ κ : ℝ, 0 < κ → ∀ β : ℝ, 0 < β → ∀ A : ℕ,
    ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
      ∀ 𝒞 : Finset (ProductBox k), (𝒞.card : ℝ) ≤ Real.log N ^ A →
        (∀ B ∈ 𝒞, B.Admissible κ β N) →
        (∑ B ∈ 𝒞, ((B.primeComplements N).card : ℝ)) ≤
          (K + ε) * (singularFactor N / Real.log N) *
              (∑ B ∈ 𝒞, (B.tuples.card : ℝ)) + ε * H N

end Goldbach1745928.V7.Correction
