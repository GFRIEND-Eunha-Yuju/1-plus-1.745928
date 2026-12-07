import Goldbach1745928.V7.Spectral.LargeSieveSym

/-!
# Symbol classes: reciprocals (spec1, leaf L3b)

`SymOn.inv`: if `r : ℝ → ℂ` is in `SymOn J U S D` and `m ≤ ‖r x‖` on `U` (`m > 0`), then
`1/r ∈ SymOn J U (J! · J! · max 1 (2/m)^{J+1}) (max 1 S · D)`.
Proof: `SymOn.comp` with the outer function `z ↦ z⁻¹` on `{z | m/2 < ‖z‖}`; its real iterated
derivatives are scalar restrictions of the complex ones (`iter_deriv_inv`).
-/

namespace Goldbach1745928.V7.Spectral.NSP

open Nat

lemma norm_iteratedFDeriv_real_inv (i : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖iteratedFDeriv ℝ i (fun w : ℂ => w⁻¹) z‖ = i ! * ‖z‖⁻¹ ^ (i + 1) := by
  have hc : ContDiffAt ℂ i (fun w : ℂ => w⁻¹) z := contDiffAt_inv ℂ hz
  rw [← hc.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have := iter_deriv_inv (𝕜 := ℂ) i z
  rw [show (fun w : ℂ => w⁻¹) = Inv.inv from rfl, this]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    norm_zpow, show (-1 - (i : ℤ)) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
    zpow_natCast, inv_pow]

theorem SymOn.inv {J : ℕ} {U : Set ℝ} (hU : IsOpen U) {S D m : ℝ} (hD : 0 ≤ D) (hm : 0 < m)
    {r : ℝ → ℂ} (hr : SymOn J U S D r) (hrm : ∀ x ∈ U, m ≤ ‖r x‖) :
    SymOn J U (J ! * (J ! * max 1 (2 / m) ^ (J + 1))) (max 1 S * D) (fun x => (r x)⁻¹) := by
  set t : Set ℂ := {z | m / 2 < ‖z‖}
  have ht : IsOpen t := isOpen_lt continuous_const continuous_norm
  have ht0 : ∀ z ∈ t, z ≠ 0 := fun z hz h => by
    simp only [t, Set.mem_ofPred_eq, h, norm_zero] at hz; linarith
  refine hr.comp hU hD ht.uniqueDiffOn (fun x hx => ?_) ?_ (fun y hy i hi => ?_)
  · show m / 2 < ‖r x‖
    linarith [hrm x hx]
  · exact fun z hz => (contDiffAt_inv ℝ (ht0 z hz)).contDiffWithinAt
  · rw [iteratedFDerivWithin_of_isOpen i ht hy, norm_iteratedFDeriv_real_inv i (ht0 y hy)]
    have hy' : m / 2 < ‖y‖ := hy
    have hy0 : 0 < ‖y‖ := by linarith
    have h1 : ‖y‖⁻¹ ≤ max 1 (2 / m) := by
      refine le_max_of_le_right ?_
      rw [inv_le_comm₀ hy0 (by positivity)]
      rw [show (2 / m)⁻¹ = m / 2 by field_simp]; exact hy'.le
    have hM : 1 ≤ max 1 (2 / m) := le_max_left _ _
    refine mul_le_mul (by exact_mod_cast Nat.factorial_le hi) ?_ (by positivity) (by positivity)
    calc ‖y‖⁻¹ ^ (i + 1) ≤ max 1 (2 / m) ^ (i + 1) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ ≤ max 1 (2 / m) ^ (J + 1) := pow_le_pow_right₀ hM (by omega)

end Goldbach1745928.V7.Spectral.NSP
