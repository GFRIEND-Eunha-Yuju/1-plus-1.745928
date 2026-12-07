import Goldbach1745928.V7.Transfer.LargeRoughSWMobPlain
import Goldbach1745928.V7.Transfer.LargeMobSW

/-!
# `lem:rough-sw`, coefficient `a = μ`

`μ(n) 1_{(n,D)=1} = ∑_{b ∣ n, b D-smooth} μ(n/b)`; for `b ≤ U^{1/2}` apply `mobius_sw` at
scale `2U/b` (moduli `q ≤ (log U)^A`), the tail `b > U^{1/2}` by Rankin; large `q` and small
`U` trivially.
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer.RoughSW

open Goldbach1745928.V7.Lichtman

/-- The `b ≤ U^{1/2}` part of the Möbius case. -/
theorem mob_main_sum {A C L U : ℝ} (hC : 0 ≤ C) (hU0 : 0 < U)
    (hL : L = Real.log U) (hL2 : 2 ≤ L) (R : ℕ) :
    ∑ b ∈ Icc 1 R with ((b : ℕ) : ℝ) ≤ U ^ (1 / 2 : ℝ),
        2 * C * (2 * U / b) / (1 / 2 * L) ^ (A + 2) ≤
      4 * 2 ^ (A + 2) * C * U / L ^ A := by
  have hL0 : 0 < L := by linarith
  have hY1 : 1 ≤ U ^ (1 / 2 : ℝ) := Real.one_le_rpow (by
    have := Real.add_one_le_exp L; rw [hL, Real.exp_log hU0] at this; linarith) (by norm_num)
  have hsum := sum_inv_filter_le hY1 R
  rw [Real.log_rpow hU0, ← hL] at hsum
  have hp0 : 0 < (1 / 2 * L) ^ (A + 2) := Real.rpow_pos_of_pos (by linarith) _
  have e : ∀ b : ℕ, 2 * C * (2 * U / b) / (1 / 2 * L) ^ (A + 2) =
      4 * C * U / (1 / 2 * L) ^ (A + 2) * (1 / (b : ℝ)) := by
    intro b; ring
  simp_rw [e]
  rw [← mul_sum]
  have hk : 2 ^ (A + 2) * (1 / 2 * L) ^ (A + 2) = L ^ A * L ^ (2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith), show (2 : ℝ) * (1 / 2 * L) = L by ring,
      ← Real.rpow_add hL0]
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have h2A : 0 < (2 : ℝ) ^ (A + 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hL2' : L ^ (2 : ℝ) = L * L := by rw [Real.rpow_two]; ring
  calc 4 * C * U / (1 / 2 * L) ^ (A + 2) * _ ≤ 4 * C * U / (1 / 2 * L) ^ (A + 2) * L := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * 2 ^ (A + 2) * C * U * L / (2 ^ (A + 2) * (1 / 2 * L) ^ (A + 2)) := by
        field_simp
    _ = 4 * 2 ^ (A + 2) * C * U / (L ^ A * L) := by
        rw [hk, hL2']; field_simp
    _ ≤ 4 * 2 ^ (A + 2) * C * U / L ^ A := by
        apply div_le_div_of_nonneg_left (by positivity) hLA
        nlinarith

end Goldbach1745928.V7.Transfer.RoughSW
