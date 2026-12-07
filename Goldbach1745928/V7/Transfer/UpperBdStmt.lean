import Goldbach1745928.V7.Transfer.UpperBoxDens
import Goldbach1745928.V7.Transfer.UpperCount
import Goldbach1745928.V7.Transfer.UpperCell

/-!
# Upper certificate (A): boundary residual mass is small (statement, for sowon)

`BdSmall`: for fixed grid `(n, m₀)`, uniformly in `Z` and `cap ≤ 1`, eventually in `N`,
`bdMass N n m₀ Z cap ≤ ∑_{j ≤ n, (j+1) m₀ < n} (2j²+4j) n^{j-1} ((1/m₀)^j + η)`.
Ingredients: `SpG_j = ∅` unless `j = 0` or `(j+1) m₀ < n` (cube test at an even index
`k ≥ j - 2` with all lower corners `≥ m₀/n` and `cap ≤ 1`); `card_bdry_le`;
`tendsto_resW` + `grid_limit_le` for every box of the FIXED finite grid
`gridBox n idx`, `idx ∈ idxSet n j`, `j ≤ n`, `m₀ ≤ idx` (finitely many: take one `N₀`).
To be proved by sowon as `bdSmall_proved : BdSmall` (new file `Transfer/UpperBdProof.lean`).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

def BdSmall : Prop :=
  ∀ (n m₀ : ℕ), 0 < n → 1 ≤ m₀ → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Z cap : ℝ, cap ≤ 1 →
    bdMass N n m₀ Z cap ≤ ∑ j ∈ (range (n + 1)).filter (fun j => (j + 1) * m₀ < n),
      ((2 * j ^ 2 + 4 * j) * n ^ (j - 1) : ℕ) * ((1 / (m₀ : ℝ)) ^ j + η)

end Goldbach1745928.V7.Transfer
