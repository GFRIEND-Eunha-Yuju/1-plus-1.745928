import Goldbach1745928.V7.Transfer.LargeMobSWStep
import Goldbach1745928.V7.Transfer.LargeMobSWOrth

/-!
# Siegel–Walfisz for the Möbius function (input of V7 `lem:rough-sw`)

Uniformly for moduli `q ≤ (log X)^B` and all prefixes `y ≤ X`, the Möbius function is
equidistributed in reduced residue classes with saving `(log X)^{-A}`.
Route: elementary bootstrap from the character form of Siegel–Walfisz for `Λ`
(goldbach-lean `nonprincipalPrimitivePsiSiegelWalfiszSource`), via
`μχ · log = -(μχ) * (Λχ)` and the Dirichlet hyperbola method.
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer

/-- **Siegel–Walfisz for `μ`** in reduced residue classes. -/
theorem mobius_sw (A B : ℝ) : ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → a.Coprime q →
    ∀ y : ℕ, (y : ℝ) ≤ X →
      |(∑ n ∈ Icc 1 y with n ≡ a [MOD q], (μ n : ℝ)) -
          (1 / (q.totient : ℝ)) * ∑ n ∈ Icc 1 y with n.Coprime q, (μ n : ℝ)| ≤
        C * X / Real.log X ^ A := by
  classical
  set k := ⌈A⌉₊ with hk
  set m := ⌈B⌉₊ with hm
  obtain ⟨c, x₀, hc, hG⟩ := MobSW.goodExp_all (2 * k) (m + 1)
  have hev := (Real.isLittleO_pow_log_id_atTop (n := 2 * k)).bound one_pos
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c * 2 ^ k + 1, max (max X₁ (Real.exp 1)) (max (Real.exp (2 ^ (m + 1))) (x₀ ^ 2)),
    fun X hX q a hq hqX ha y hy => ?_⟩
  have hXe : Real.exp 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  set L := Real.log X with hL
  have hL1 : 1 ≤ L := by rw [hL, Real.le_log_iff_exp_le hX0]; exact hXe
  have hLm : 2 ^ (m + 1) ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hX0]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hLA : L ^ A ≤ L ^ k := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil A)
  have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos (by linarith) A
  have hLk : L ^ k ≤ Real.sqrt X := by
    have h := hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), id,
      abs_of_nonneg hX0.le, one_mul] at h
    rw [← Real.sqrt_sq (by positivity : 0 ≤ L ^ k)]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul, mul_comm]; exact h)
  have hE0 : 0 ≤ (c * 2 ^ k + 1) * X / L ^ A := by positivity
  refine MobSW.orth_bound q a y hq ha _ hE0 fun χ hχ => ?_
  by_cases hys : (y : ℝ) ≤ X / L ^ A
  · refine (MobSW.norm_Mf_muChi_le χ y).trans (hys.trans ?_)
    rw [mul_div_assoc]
    have h1 : 0 ≤ X / L ^ A := by positivity
    have h2 : 0 ≤ c * 2 ^ k := by positivity
    nlinarith [mul_nonneg h2 h1]
  push Not at hys
  have hsq : Real.sqrt X ≤ y := by
    refine le_trans ?_ hys.le
    rw [le_div_iff₀ hLApos]
    calc Real.sqrt X * L ^ A ≤ Real.sqrt X * Real.sqrt X :=
          mul_le_mul_of_nonneg_left (hLA.trans hLk) (Real.sqrt_nonneg _)
      _ = X := Real.mul_self_sqrt hX0.le
  have hsqpos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le hsqpos hsq
  have hly : L / 2 ≤ Real.log y := by
    have := Real.log_le_log hsqpos hsq
    rwa [Real.log_sqrt hX0.le] at this
  have hx0y : x₀ ≤ y := by
    have h1 : x₀ ^ 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq_eq_abs] at h2
    linarith [le_abs_self x₀]
  have hqy : (q : ℝ) ≤ Real.log y ^ (m + 1) := by
    have h1 : L ^ B ≤ L ^ m := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil B)
    exact hqX.trans (h1.trans ((MobSW.pow_le_half_pow L m hLm).trans
      (pow_le_pow_left₀ (by positivity) hly _)))
  have hb := hG y hx0y q hq χ hχ hqy
  have hly0 : 0 ≤ Real.log y := le_trans (by positivity) hly
  rw [pow_mul, Real.sq_sqrt hly0] at hb
  have hpow : (L / 2) ^ k ≤ Real.log y ^ k := pow_le_pow_left₀ (by positivity) hly k
  have hL2 : 0 < (L / 2) ^ k := by positivity
  calc ‖MobSW.Mf (MobSW.muChi χ) y‖ ≤ c * y / Real.log y ^ k := hb
    _ ≤ c * X / (L / 2) ^ k :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hy hc) hL2 hpow
    _ = c * 2 ^ k * X / L ^ k := by rw [div_pow]; field_simp
    _ ≤ c * 2 ^ k * X / L ^ A := div_le_div_of_nonneg_left (by positivity) hLApos hLA
    _ ≤ (c * 2 ^ k + 1) * X / L ^ A := by
        apply div_le_div_of_nonneg_right _ hLApos.le; nlinarith

end Goldbach1745928.V7.Transfer
