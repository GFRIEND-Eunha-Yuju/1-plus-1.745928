import Goldbach1745928.V7.Transfer.UpperCubeSum

/-!
# Upper certificate (A): the integer level exponent

`capN N cap = log(⌊N^cap⌋ + 1)/log N`, so that `N^{capN} = ⌊N^cap⌋ + 1` (the Rosser level),
`cap < capN ≤ cap + log 2 / log N` (for `cap ≥ 0`).
-/

namespace Goldbach1745928.V7.Transfer

/-- The exponent of the integer level `⌊N^cap⌋ + 1`. -/
noncomputable def capN (N : ℕ) (cap : ℝ) : ℝ :=
  Real.log ((⌊(N : ℝ) ^ cap⌋₊ + 1 : ℕ) : ℝ) / Real.log N

theorem rpow_capN {N : ℕ} (hN : 1 < N) (cap : ℝ) :
    (N : ℝ) ^ capN N cap = ((⌊(N : ℝ) ^ cap⌋₊ + 1 : ℕ) : ℝ) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos hN1
  unfold capN
  rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hl.ne', Real.exp_log (by positivity)]

theorem capN_ge {N : ℕ} (hN : 1 < N) (cap : ℝ) : cap ≤ capN N cap := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos hN1
  unfold capN
  rw [le_div_iff₀ hl, ← Real.log_rpow (by linarith)]
  refine Real.log_le_log (by positivity) ?_
  have := Nat.lt_floor_add_one ((N : ℝ) ^ cap)
  push_cast; linarith

theorem capN_le {N : ℕ} (hN : 1 < N) {cap : ℝ} (hcap : 0 ≤ cap) :
    capN N cap ≤ cap + Real.log 2 / Real.log N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos hN1
  have hx : 1 ≤ (N : ℝ) ^ cap := Real.one_le_rpow hN1.le hcap
  unfold capN
  rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne', ← Real.log_rpow (by linarith),
    ← Real.log_mul (by positivity) (by norm_num)]
  refine Real.log_le_log (by positivity) ?_
  have := Nat.floor_le (show 0 ≤ (N : ℝ) ^ cap by linarith)
  push_cast; linarith

end Goldbach1745928.V7.Transfer
