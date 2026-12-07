import Mathlib

/-!
# P3 leaf: derivatives of `√x` on `(N/4, 4N)` (spec1)

`‖(√·)^{(i)}(x)‖ ≤ 2√N · i! · (4/N)^i` for `x ∈ (N/4, 4N)`.
-/

namespace Goldbach1745928.V7.Spectral.P3

open Nat

lemma abs_descPochhammer_half_le (i : ℕ) :
    |(descPochhammer ℝ i).eval (1 / 2 : ℝ)| ≤ i ! := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [descPochhammer_succ_eval, abs_mul, Nat.factorial_succ, Nat.cast_mul]
    have h : |(1 / 2 : ℝ) - i| ≤ (i + 1 : ℕ) := by
      rw [abs_le]; push_cast; constructor <;> linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    rw [mul_comm ((i + 1 : ℕ) : ℝ)]
    exact mul_le_mul ih h (abs_nonneg _) (by positivity)

theorem sqrt_deriv_bound {N : ℝ} (hN : 0 < N) (i : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (N / 4) (4 * N)) :
    ‖iteratedDerivWithin i (fun x => Real.sqrt x) (Set.Ioo (N / 4) (4 * N)) x‖ ≤
      2 * Real.sqrt N * i ! * (4 / N) ^ i := by
  rw [iteratedDerivWithin_of_isOpen_eq_iterate isOpen_Ioo hx]
  have hs : (fun x : ℝ => Real.sqrt x) = fun x => x ^ (1 / 2 : ℝ) := by
    funext y; exact Real.sqrt_eq_rpow y
  rw [hs, Real.iter_deriv_rpow_const, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hx0 : 0 < x := by linarith [hx.1]
  have hp : x ^ ((1 / 2 : ℝ) - i) = Real.sqrt x * (x ^ i)⁻¹ := by
    rw [Real.rpow_sub hx0, Real.rpow_natCast, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [abs_of_pos (Real.rpow_pos_of_pos hx0 _), hp]
  have h1 : Real.sqrt x ≤ 2 * Real.sqrt N := by
    calc Real.sqrt x ≤ Real.sqrt (4 * N) := Real.sqrt_le_sqrt hx.2.le
      _ = 2 * Real.sqrt N := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have h2 : (x ^ i)⁻¹ ≤ (4 / N) ^ i := by
    rw [← inv_pow, show (4 / N) = (N / 4)⁻¹ by field_simp]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hx.1.le) i
  calc |(descPochhammer ℝ i).eval (1 / 2 : ℝ)| * (Real.sqrt x * (x ^ i)⁻¹)
      ≤ i ! * (2 * Real.sqrt N * (4 / N) ^ i) := by
        gcongr
        · exact abs_descPochhammer_half_le i
    _ = _ := by ring

end Goldbach1745928.V7.Spectral.P3
