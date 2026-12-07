import Goldbach1745928.V7.Spectral.CompPoissonAux

/-!
# Completion step, leaf: Poisson summation of the inner `d`-sum (owner: yuju)

For `q = sc`, `(r, q) = 1`, splitting `d` by residues mod `q` and applying Poisson
summation (Mathlib `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable` to `t ↦ G(qt)`):
`∑_{(d,q)=1} G(d) e(an \overline{rd}/q) = ∑_{h∈ℤ} ǧ_h ∑_{x∈(ℤ/q)^×} e((hx + an\overline{rx})/q)`,
and the substitution `y = sgn·r x` turns the `x`-sum into `S(m r̄, sgn·an; q)` (`h = sgn·m`).
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Compl

/-- The `m ≥ 1` term of the Poisson expansion (both signs). -/
def mTerm (a : ℤ) (g : (Fin 5 → ℝ) → ℂ) (c n r s m : ℕ) : ℂ :=
  ∑ sgn ∈ ({1, -1} : Finset ℤ),
    dualWeight g sgn c m n r s *
      kloosterman ((m * invMod r (s * c) : ℕ) : ℤ) (sgn * a * n) (s * c)

/-- Poisson summation for the inner `d`-sum. -/
theorem innerD_hasSum (a : ℤ) (D : ℝ) (g : (Fin 5 → ℝ) → ℂ) (c n r s : ℕ)
    (hc : 0 < c) (hs : 0 < s) (hrq : Nat.Coprime r (s * c))
    (hG : ContDiff ℝ 2 (fun t : ℝ => g ![(c : ℝ), t, n, r, s]))
    (hGc : HasCompactSupport (fun t : ℝ => g ![(c : ℝ), t, n, r, s]))
    (hsupp : ∀ t : ℝ, g ![(c : ℝ), t, n, r, s] ≠ 0 → 0 < t ∧ t ≤ 2 * D)
    (hsum : Summable (fun m : ℕ =>
      ‖dualWeight g 1 c m n r s‖ + ‖dualWeight g (-1) c m n r s‖)) :
    HasSum (fun m : ℕ => mTerm a g c n r s (m + 1))
      (innerD a D g c n r s - zeroC a g c n r s) :=
  innerD_hasSum_aux a D g c n r s hc hs hrq hG hGc hsupp hsum

end Compl

end Goldbach1745928.V7.Spectral
