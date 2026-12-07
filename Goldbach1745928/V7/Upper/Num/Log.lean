import Mathlib

/-! # Rational bounds for `log (h / l)`

With `x = 1 - l / h ∈ [0, 1)`, `log (h / l) = -log (1 - x)` and Mathlib's
`Real.abs_log_sub_add_sum_range_le` gives `|log (h/l) - S_n(x)| ≤ x^(n+1) / (1 - x)`,
`S_n(x) = ∑_{i<n} x^(i+1)/(i+1)`. -/

namespace Goldbach1745928.V7.Upper.Num

open Finset

def logS (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => logS x n + x ^ (n + 1) / (n + 1)

def logErr (x : ℚ) (n : ℕ) : ℚ := x ^ (n + 1) / (1 - x)

/-- Lower and upper bounds of `log (h / l)` with `n` series terms. -/
def logLo (l h : ℚ) (n : ℕ) : ℚ := logS (1 - l / h) n - logErr (1 - l / h) n
def logHi (l h : ℚ) (n : ℕ) : ℚ := logS (1 - l / h) n + logErr (1 - l / h) n

theorem logS_cast (x : ℚ) (n : ℕ) :
    ((logS x n : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ (i + 1) / (i + 1) := by
  induction n with
  | zero => simp [logS]
  | succ n ih => rw [logS, sum_range_succ]; push_cast; rw [ih]

theorem log_div_bounds {l h : ℚ} (hl : 0 < l) (hlh : l ≤ h) (n : ℕ) :
    (logLo l h n : ℝ) ≤ Real.log ((h : ℝ) / l) ∧ Real.log ((h : ℝ) / l) ≤ logHi l h n := by
  have hh : (0 : ℚ) < h := hl.trans_le hlh
  set x : ℚ := 1 - l / h with hx
  have hx0 : 0 ≤ x := by
    rw [hx, sub_nonneg, div_le_one hh]; exact hlh
  have hx1 : x < 1 := by rw [hx]; have : 0 < l / h := div_pos hl hh; linarith
  have hxr0 : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hxr1 : (x : ℝ) < 1 := by exact_mod_cast hx1
  have habs : |(x : ℝ)| < 1 := by rw [abs_of_nonneg hxr0]; exact hxr1
  have key := Real.abs_log_sub_add_sum_range_le habs n
  rw [abs_of_nonneg hxr0] at key
  have hlog : Real.log (1 - (x : ℝ)) = -Real.log ((h : ℝ) / l) := by
    have : (1 : ℝ) - x = (l : ℝ) / h := by rw [hx]; push_cast; ring
    rw [this, ← Real.log_inv, inv_div]
  rw [hlog, ← sub_eq_add_neg, abs_le] at key
  have e1 : ((logLo l h n : ℚ) : ℝ) = ((logS x n : ℚ) : ℝ) - (x : ℝ) ^ (n + 1) / (1 - x) := by
    simp only [logLo, logErr, ← hx]; push_cast; ring
  have e2 : ((logHi l h n : ℚ) : ℝ) = ((logS x n : ℚ) : ℝ) + (x : ℝ) ^ (n + 1) / (1 - x) := by
    simp only [logHi, logErr, ← hx]; push_cast; ring
  rw [e1, e2, logS_cast]
  constructor <;> linarith [key.1, key.2]

end Goldbach1745928.V7.Upper.Num
