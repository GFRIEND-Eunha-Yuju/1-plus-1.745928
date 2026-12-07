import Mathlib

/-!
# Scales for the Möbius bootstrap

For `x` with `ℓ = log x`, `s = √ℓ`, `r = √s ≥ 2`, put `V = ⌊e^r⌋` and `U = x / V`.
-/

namespace Goldbach1745928.V7.Transfer.MobSW

theorem scale_V (r : ℝ) (hr : 2 ≤ r) :
    Real.exp r / 2 ≤ (⌊Real.exp r⌋₊ : ℝ) ∧ (⌊Real.exp r⌋₊ : ℝ) ≤ Real.exp r ∧
      2 ≤ ⌊Real.exp r⌋₊ ∧ r / 2 ≤ Real.log ⌊Real.exp r⌋₊ ∧ Real.log ⌊Real.exp r⌋₊ ≤ r := by
  have he := Real.add_one_le_exp r
  have hpos := Real.exp_pos r
  have h1 := Nat.floor_le hpos.le
  have h2 := Nat.lt_floor_add_one (Real.exp r)
  have hV : Real.exp r / 2 ≤ (⌊Real.exp r⌋₊ : ℝ) := by linarith
  have hV2 : 2 ≤ ⌊Real.exp r⌋₊ := by
    have : (2 : ℝ) < ⌊Real.exp r⌋₊ + 1 := by linarith
    have : (1 : ℝ) < ⌊Real.exp r⌋₊ := by linarith
    exact_mod_cast this
  have hVpos : (0 : ℝ) < ⌊Real.exp r⌋₊ := by linarith
  refine ⟨hV, h1, hV2, ?_, ?_⟩
  · have := Real.log_le_log (by positivity) hV
    rw [Real.log_div hpos.ne' (by norm_num), Real.log_exp] at this
    have := Real.log_two_lt_d9
    linarith
  · have := Real.log_le_log hVpos h1
    rwa [Real.log_exp] at this

theorem scale_U (x V : ℕ) (hV : 0 < V) :
    x / V * V ≤ x ∧ x < (x / V + 1) * V ∧ x / V ≤ x ∧ (x : ℝ) / V - 1 < (x / V : ℕ) ∧
      ((x / V : ℕ) : ℝ) ≤ x / V := by
  have h1 := Nat.div_add_mod x V
  have h2 := Nat.mod_lt x hV
  refine ⟨Nat.div_mul_le_self x V, ?_, Nat.div_le_self x V, ?_, Nat.cast_div_le⟩
  · rw [add_mul, one_mul, mul_comm]; omega
  · have h3 : x < (x / V + 1) * V := by rw [add_mul, one_mul, mul_comm]; omega
    have h3' : (x : ℝ) < ((x / V : ℕ) + 1) * V := by exact_mod_cast h3
    have hV' : (0 : ℝ) < V := by exact_mod_cast hV
    rw [div_sub_one hV'.ne', div_lt_iff₀ hV']
    linarith

/-- Lower bound `log U ≥ ℓ/2` for `U = x / ⌊e^r⌋`, `r^4 = log x`. -/
theorem scale_logU (x : ℕ) (r : ℝ) (hr : 2 ≤ r) (hx : Real.log x = r ^ 4) :
    Real.log x / 2 ≤ Real.log (x / ⌊Real.exp r⌋₊ : ℕ) ∧ 1 ≤ (x / ⌊Real.exp r⌋₊ : ℕ) := by
  obtain ⟨hV1, hV2, hV3, -, -⟩ := scale_V r hr
  set V := ⌊Real.exp r⌋₊
  obtain ⟨-, -, -, hU, -⟩ := scale_U x V (by omega)
  set U := x / V
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hx; nlinarith [pow_pos (by linarith : (0 : ℝ) < r) 4]
    · exact h
  have hxe : (x : ℝ) = Real.exp (r ^ 4) := by
    rw [← hx, Real.exp_log (by exact_mod_cast hx0)]
  have hVpos : (0 : ℝ) < V := by have : (2 : ℝ) ≤ V := by exact_mod_cast hV3
                                 linarith
  have hr4 : r ^ 4 / 2 ≥ r + 1 := by nlinarith [sq_nonneg r, sq_nonneg (r - 2)]
  -- x / V ≥ e^{r^4 - r} ≥ 2 e^{r^4/2}
  have hxV : 2 * Real.exp (r ^ 4 / 2) ≤ (x : ℝ) / V := by
    rw [le_div_iff₀ hVpos, hxe]
    calc 2 * Real.exp (r ^ 4 / 2) * V ≤ 2 * Real.exp (r ^ 4 / 2) * Real.exp r :=
          mul_le_mul_of_nonneg_left hV2 (by positivity)
      _ = 2 * Real.exp (r ^ 4 / 2 + r) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp 1 * Real.exp (r ^ 4 / 2 + r) := by
          have := Real.add_one_le_exp 1
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Real.exp (1 + (r ^ 4 / 2 + r)) := by rw [← Real.exp_add]
      _ ≤ Real.exp (r ^ 4) := Real.exp_le_exp.mpr (by linarith)
  have he1 : 1 ≤ Real.exp (r ^ 4 / 2) := Real.one_le_exp (by positivity)
  have hUe : Real.exp (r ^ 4 / 2) ≤ (U : ℝ) := by linarith
  have hU1 : (1 : ℝ) ≤ U := le_trans he1 hUe
  refine ⟨?_, by exact_mod_cast hU1⟩
  rw [hx]
  have := Real.log_le_log (by positivity) hUe
  rwa [Real.log_exp] at this

/-- `e^r ≥ 2 r^n` for `r ≥ 2 (n+1)!`. -/
theorem exp_ge_two_pow (n : ℕ) (r : ℝ) (hr : 2 * (n + 1).factorial ≤ r) :
    2 * r ^ n ≤ Real.exp r := by
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have h := Real.pow_div_factorial_le_exp r hr0 (n + 1)
  refine le_trans ?_ h
  rw [le_div_iff₀ hf, pow_succ]
  have := mul_le_mul_of_nonneg_left hr (pow_nonneg hr0 n)
  linarith

end Goldbach1745928.V7.Transfer.MobSW
