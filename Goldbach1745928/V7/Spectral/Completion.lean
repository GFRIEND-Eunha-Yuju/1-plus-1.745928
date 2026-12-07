import Goldbach1745928.V7.Spectral.CompDyadic

/-!
# Spectral layer: Theorem 1.8 (`q₀ = 1`) from Theorem 10.2 by completion of sums (owner: yuju)

Route (DI Theorem 12 / Drappeau Theorem 2.1).  For fixed `c, n, r, s` with `(c, r) = 1`
(otherwise the `d`-sum is empty), Poisson summation in `d` modulo `q = sc` gives
`∑_d g(c,d,n,r,s) e(an \overline{rd}/q) = ∑_{h ∈ ℤ} ǧ_h S(h r̄, an; q)`,
`ǧ_h = q⁻¹ ∫ g(c,t,n,r,s) e(-ht/q) dt` (`dualWeight`).  Split `h`:
* `h = 0`: Ramanujan sums, bounded by `zero_sum_le` against the `D²NR‖b‖²` part of `𝒥²`;
* `1 ≤ |h| ≤ H`, `H ≍ (CS/D) X^{2ε₀}`: dyadic pieces `m = |h| ∼ M`, each a `quintDual`,
  bounded by Theorem 10.2 and `numerics` (`(D/CS)² L₁² M ≤ 4 X^{4ε₀} 𝒥²`);
* `|h| > H`: integration by parts (`tail_le`), negligible.

Proved, axiom-clean (leaves in `Comp*.lean`).
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral


/-- Theorem 1.8 (`q₀ = 1`) from Theorem 10.2 (dual form). -/
theorem lichtmanThm18Q1_of_thm102_proved (h : LichtmanThm102) : LichtmanThm18Q1 :=
  Compl.thm18Q1_of_dyadic (Compl.thm18Q1_of_thm102 h)

end Goldbach1745928.V7.Spectral
