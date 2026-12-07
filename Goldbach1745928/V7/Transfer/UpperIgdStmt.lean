import Goldbach1745928.V7.Transfer.LowerProof

/-!
# Upper certificate (A): the upper integrand (statement, for sowon)

`UpperIntegrand`: for a regular marked term with `(1+c) z ≤ T - Σt` on `D` (so `s(t) ≥ 1`):
the integrand `termIntegrand vF m` is integrable on `D` and nonnegative there, `1/∏t` is
integrable on `D`, and `markedDensity F = 4 ∫_D termIntegrand vF m` (`SieveProfiles.eqOn_vF`).
(Continuity of `vF` on `[1,∞)`: `sieveProfiles_vF_vf.upper_cont`; bound `vF ≤ 1` on `[1,∞)`;
measurability as in `integrableOn_termIntegrand`.)
To be proved by sowon as `upperIntegrand_proved : UpperIntegrand`.
-/

open MeasureTheory

namespace Goldbach1745928.V7.Transfer

def UpperIntegrand : Prop :=
  ∀ (F f : ℝ → ℝ) (r : ℕ) (m : MarkedTerm r) (h c : ℝ), SieveProfiles F f → m.Regular h →
    0 < c → (∀ t ∈ m.D, (1 + c) * m.z t ≤ m.T t - ∑ i, t i) →
    IntegrableOn (termIntegrand Sieve.vF m) m.D ∧ (∀ t ∈ m.D, 0 ≤ termIntegrand Sieve.vF m t) ∧
      IntegrableOn (fun t : Fin r → ℝ => 1 / ∏ i, t i) m.D ∧
      markedDensity F m.D m.z m.T = 4 * ∫ t in m.D, termIntegrand Sieve.vF m t

end Goldbach1745928.V7.Transfer
