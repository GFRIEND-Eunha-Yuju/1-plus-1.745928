import Goldbach1745928.V7.Transfer.DistSmallAsym

/-!
# V7 §3.8: analytic facts for a medium cell

* `z0_le_z0`, `ev_z0_mono`: `z₀(y) = y^{1/(log log y)³}` is increasing on `[N^{1/2}, N]`
  for large `N` (so `z₀(N)`-rough integers are `z₀(x)`-rough for `x ≤ N`).
* `absorb6`: the final absorption of the logarithmic losses.
-/

open Filter

namespace Goldbach1745928.V7.Transfer

/-- `(ℓ + a)³ ≤ (1 + a) ℓ³` for `ℓ ≥ 6`, `0 ≤ a ≤ 1`. -/
theorem cube_shift_le {ℓ a : ℝ} (hℓ : 6 ≤ ℓ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (ℓ + a) ^ 3 ≤ (1 + a) * ℓ ^ 3 := by
  have h1 : 3 * ℓ ^ 2 + 3 * a * ℓ + a ^ 2 ≤ ℓ ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 ha0]

/-- Monotonicity of `t ↦ t / (log t)³` on `[t, 2t]` for `log t ≥ 6`. -/
theorem div_log_cube_le {t T : ℝ} (ht : 6 ≤ Real.log t) (htT : t ≤ T) (hT2 : T ≤ 2 * t) :
    t / Real.log t ^ 3 ≤ T / Real.log T ^ 3 := by
  have ht0 : 0 < t := by
    rcases (show (0 : ℝ) ≤ t by linarith).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at ht; linarith
  have hT0 : 0 < T := by linarith
  set ℓ := Real.log t
  set a := Real.log (T / t) with ha
  have hTt : 1 ≤ T / t := (one_le_div ht0).mpr htT
  have ha0 : 0 ≤ a := Real.log_nonneg hTt
  have ha1 : a ≤ T / t - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hT2' : T / t ≤ 2 := (div_le_iff₀ ht0).mpr (by linarith)
  have hL : Real.log T = ℓ + a := by
    rw [ha, Real.log_div hT0.ne' ht0.ne']; ring
  rw [hL, div_le_div_iff₀ (by positivity) (by positivity)]
  have hc := cube_shift_le ht ha0 (by linarith)
  have hT1 : t * (1 + a) ≤ T := by
    have : 1 + a ≤ T / t := by linarith
    calc t * (1 + a) ≤ t * (T / t) := mul_le_mul_of_nonneg_left this ht0.le
      _ = T := by field_simp
  calc t * (ℓ + a) ^ 3 ≤ t * ((1 + a) * ℓ ^ 3) := mul_le_mul_of_nonneg_left hc ht0.le
    _ = t * (1 + a) * ℓ ^ 3 := by ring
    _ ≤ T * ℓ ^ 3 := mul_le_mul_of_nonneg_right hT1 (by positivity)

theorem z0_le_z0 {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) (hyx : Real.log y ≤ 2 * Real.log x)
    (hl : 6 ≤ Real.log (Real.log x)) : Lichtman.z0 x ≤ Lichtman.z0 y := by
  unfold Lichtman.z0
  have hy : 0 < y := by linarith
  rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hy, Real.exp_le_exp]
  have h := div_log_cube_le hl (Real.log_le_log (by linarith) hxy) hyx
  rw [mul_one_div, mul_one_div]; exact h

theorem ev_z0_mono :
    ∀ᶠ N : ℕ in atTop,
      ∀ x : ℝ, (N : ℝ) ^ (1 / 2 : ℝ) ≤ x → x ≤ N → Lichtman.z0 x ≤ Lichtman.z0 N := by
  have hll := ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop))
  filter_upwards [hll.eventually_ge_atTop 6, eventually_ge_atTop 1] with N hl hN1 x hx1 hxN
  simp only [Function.comp] at hl
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set s := (N : ℝ) ^ (1 / 2 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1' (by norm_num)
  have hls : 0 < Real.log s := by
    rcases (Real.log_nonneg hs1).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hl; linarith
  have hs1' : 1 < s := by
    by_contra h; push Not at h
    have : s = 1 := le_antisymm h hs1
    rw [this, Real.log_one] at hls; exact lt_irrefl _ hls
  have hx1' : 1 < x := hs1'.trans_le hx1
  have hlx : Real.log s ≤ Real.log x := Real.log_le_log (by linarith) hx1
  refine z0_le_z0 hx1' hxN ?_ (hl.trans (Real.log_le_log hls hlx))
  have : Real.log s = (1 / 2) * Real.log N := by
    rw [hs, Real.log_rpow (by linarith)]
  linarith

theorem absorb6 {L N K₀ A : ℝ} (hL : 1 ≤ L) (hN : 0 ≤ N) (hK : K₀ ≤ L) :
    K₀ * L ^ 5 * (N / L ^ (|A| + 6)) ≤ N / L ^ A := by
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (|A| + 6) = L ^ |A| * L * L ^ 5 := by
    rw [show |A| + 6 = |A| + 1 + 5 by ring, Real.rpow_add hL0, Real.rpow_add hL0,
      Real.rpow_one]
    norm_cast
  have hLA : 0 < L ^ |A| := Real.rpow_pos_of_pos hL0 _
  have heq : K₀ * L ^ 5 * (N / L ^ (|A| + 6)) = (K₀ / L) * (N / L ^ |A|) := by
    rw [hsplit]; field_simp
  rw [heq]
  have h1 : K₀ / L ≤ 1 := (div_le_one hL0).mpr hK
  have h2 : N / L ^ |A| ≤ N / L ^ A :=
    div_le_div_of_nonneg_left hN (Real.rpow_pos_of_pos hL0 _)
      (Real.rpow_le_rpow_of_exponent_le hL (le_abs_self A))
  have h3 : 0 ≤ N / L ^ |A| := by positivity
  calc K₀ / L * (N / L ^ |A|) ≤ 1 * (N / L ^ |A|) := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ N / L ^ A := by rw [one_mul]; exact h2

end Goldbach1745928.V7.Transfer
