import Mathlib

/-!
# Generic eventual comparisons of powers and logarithms (real variable)
-/

open Filter

namespace Goldbach1745928.V7.Transfer

/-- `K x^a (log x)^B ≤ x` eventually, for `a < 1`. -/
theorem nmA_core {a : ℝ} (ha : a < 1) (K B : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * x ^ a * Real.log x ^ B ≤ x := by
  set K' := max K 1 with hK'
  have hK'pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1 := (isLittleO_log_rpow_rpow_atTop B (sub_pos.2 ha)).bound (inv_pos.2 hK'pos)
  filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
  have hxa : 0 ≤ x ^ a := by positivity
  have hlb : 0 ≤ Real.log x ^ B := by positivity
  calc K * x ^ a * Real.log x ^ B ≤ K' * x ^ a * Real.log x ^ B := by
        gcongr; exact le_max_left _ _
    _ ≤ K' * x ^ a * (K'⁻¹ * x ^ (1 - a)) := by gcongr
    _ = x ^ a * x ^ (1 - a) := by field_simp
    _ = x := by rw [← Real.rpow_add hx0]; simp

/-- `K x^a < x^b` eventually, for `a < b`. -/
theorem nmA_lt {a b : ℝ} (hab : a < b) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * x ^ a < x ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.2 hab)).eventually_gt_atTop (max K 0)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hxa : 0 < x ^ a := by positivity
  calc K * x ^ a ≤ max K 0 * x ^ a := by gcongr; exact le_max_left _ _
    _ < x ^ (b - a) * x ^ a := by gcongr
    _ = x ^ b := by rw [← Real.rpow_add hx0]; simp

theorem nmA_log_ge (M : ℝ) : ∀ᶠ x : ℝ in atTop, M ≤ Real.log x :=
  Real.tendsto_log_atTop.eventually_ge_atTop M

theorem nmA_loglog_ge (M : ℝ) : ∀ᶠ x : ℝ in atTop, M ≤ Real.log (Real.log x) :=
  (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop M

/-- Transfer a real eventual statement to naturals. -/
theorem nmA_nat {P : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, P x) :
    ∀ᶠ N : ℕ in atTop, P (N : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h

/-- `1 + log (2x) ≤ 2 log x` once `log x ≥ 2`. -/
theorem nmA_L_le {x : ℝ} (hx0 : 0 < x) (hx : 2 ≤ Real.log x) :
    1 ≤ 1 + Real.log (2 * x) ∧ 1 + Real.log (2 * x) ≤ 2 * Real.log x := by
  rw [Real.log_mul (by norm_num) hx0.ne']
  have := Real.log_two_lt_d9; have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  constructor <;> linarith

end Goldbach1745928.V7.Transfer
