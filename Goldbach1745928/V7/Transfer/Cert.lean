import Goldbach1745928.V7.Transfer.Tree
import Goldbach1745928.V7.Lichtman.Prop52Statement

/-!
# V7 §3.4–§3.10: level-2 split (construction certificate ↔ distribution)

A `Certificate` records the shape of the constructed bounding coefficient
(V7 (P4) after restoration, Lemma `lem:restoration`):
`ρ = ρ_BV + ∑_P coef_P · (γ_cells * λ₀)`, where
* `ρ_BV` is a bounded coefficient at level `≤ N^{1/2-δ}`, allowed only on rank-one
  boxes (designated below-half terms, Bombieri–Vinogradov);
* each `Piece` is a labelled product of prime cells (`cellCount`) convolved with a
  1-bounded small-prime coefficient `λ₀` at its own level `N^{eps}`, `0 < eps ≤ ε₀`,
  and its exponent list (upper cell exponents, then `eps`) is `Factorable δ` (Lichtman (6.3) with margin,
  for every first bilinear scale): this is what Proposition 5.2 consumes.
All sizes are bounded by a constant `M` fixed before `N → ∞`.

* `exists_upperCertified_proved` (UpperChoice.lean) / `exists_lowerCertified_final` (LowerFinal.lean) (V7 §3.2–§3.5, sieve side):
  the sieve data exist with a certificate.
* `distributionOK_of_certificate` (V7 §3.6–§3.9, analytic side): certified
  coefficients are well distributed, from Lichtman Prop 5.2.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- A prime cell `[lo, hi)`. -/
structure Cell where
  lo : ℕ
  hi : ℕ

/-- Labelled tuples of primes of `𝒫_N`, one in each cell. -/
noncomputable def cellTuples (N : ℕ) (cs : List Cell) : Finset (Fin cs.length → ℕ) :=
  Fintype.piFinset fun v => (Ico (cs.get v).lo (cs.get v).hi).filter (· ∈ allowedPrimes N)

/-- `γ(q) = #{(ℓ_v) : ℓ_v ∈ cell v, ∏ ℓ_v = q}`. -/
noncomputable def cellCount (N : ℕ) (cs : List Cell) (q : ℕ) : ℝ :=
  (((cellTuples N cs).filter fun ℓ => ∏ v, ℓ v = q).card : ℝ)

/-- A labelled cell product with a small-prime coefficient attached. -/
structure Piece where
  cells : List Cell
  coef : ℝ
  small : ℕ → ℝ
  /-- the level exponent of the small-prime coefficient -/
  eps : ℝ

/-- `coef · (γ_cells * λ₀)(d)`. -/
noncomputable def Piece.coeff (N : ℕ) (P : Piece) (d : ℕ) : ℝ :=
  P.coef * ∑ qe ∈ d.divisorsAntidiagonal, cellCount N P.cells qe.1 * P.small qe.2

/-- The exponent list of a piece: upper cell exponents, then the small-prime level. -/
noncomputable def Piece.exps (N : ℕ) (P : Piece) : List ℝ :=
  (P.cells.map fun c => Real.log c.hi / Real.log N) ++ [P.eps]

/-- A piece admissible for Proposition 5.2 at `N`. -/
structure Piece.Legal (δ ε₀ : ℝ) (N Q : ℕ) (P : Piece) : Prop where
  eps_pos : 0 < P.eps
  eps_le : P.eps ≤ ε₀
  small_supp : ∀ e, P.small e ≠ 0 → 1 ≤ e ∧ (e : ℝ) ≤ (N : ℝ) ^ P.eps ∧ e.Coprime N
  small_bdd : ∀ e, |P.small e| ≤ 1
  factorable : Factorable δ (P.exps N)
  supp : ∀ d, P.coeff N d ≠ 0 → d ≤ Q
  /-- cell primes do not divide the small-weight support, so the factorization `d = q·e`
  is unique and `|γ * λ₀| ≤ (#cells)!` -/
  cell_coprime : ∀ c ∈ P.cells, ∀ p e : ℕ, p.Prime → c.lo ≤ p → P.small e ≠ 0 → ¬ p ∣ e

/-- The construction certificate of a bounding coefficient, with size bound `M`. -/
structure Certificate (δ ε₀ M : ℝ) (k N Q : ℕ) (ρ : ℕ → ℝ) : Prop where
  level : (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ)
  split : ∃ ρbv : ℕ → ℝ, ∃ ps : List Piece,
    (∀ d, ρ d = ρbv d + (ps.map fun P => P.coeff N d).sum) ∧
    (∀ d, |ρbv d| ≤ M) ∧
    (∀ d, ρbv d ≠ 0 → k = 1 ∧ 1 ≤ d ∧ d ≤ Q ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 2 - δ) ∧ d.Coprime N) ∧
    (ps.length : ℝ) ≤ M ∧
    ∀ P ∈ ps, (P.cells.length : ℝ) ≤ M ∧ |P.coef| ≤ M ∧ P.Legal δ ε₀ N Q
  supp : ∀ d, ρ d ≠ 0 → 1 ≤ d ∧ d ≤ Q

end Goldbach1745928.V7.Transfer
