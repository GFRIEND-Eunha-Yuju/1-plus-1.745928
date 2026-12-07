import Goldbach1745928.V7.Lichtman.DispersionWgoodH4

/-! # `LeafWgood`, H5: the final scale arithmetic -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

/-- With `u = QEF`, `v = SR`, `P = uvN`: the total error `2⁷uv²(4N²Cₖ/x³ + 8N²/(uv))` is
`≤ C x²/(uML)`. -/
theorem wgh_final {u v N M L x Ck c₀ ε : ℝ} (hu : 0 < u) (hv : 1 / 4 ≤ v) (hN : 1 ≤ N)
    (hM : 1 ≤ M) (hL0 : 0 < L) (hx : 1 ≤ x) (hCk : 0 ≤ Ck) (hc₀ : 1 ≤ c₀) (hε : 0 < ε) (hε1 : ε < 1)
    (hP : u * v * N ≤ 2 * x ^ (1 - 8 * ε)) (hNM : N * M ≤ c₀ * x) (hL : L ≤ x ^ ε) :
    2 ^ 7 * u * v ^ 2 * (4 * N ^ 2 * (Ck / x ^ 3) + 8 * N ^ 2 / (u * v)) ≤
      (2 ^ 14 * Ck * c₀ + 2 ^ 11 * c₀) * x ^ 2 / (u * M * L) := by
  have hx0 : 0 < x := by linarith
  have hv0 : 0 < v := by linarith
  have hP0 : 0 ≤ u * v * N := by positivity
  have hPx : u * v * N ≤ 2 * x := by
    refine hP.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    calc x ^ (1 - 8 * ε) ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = x := rpow_one x
  have hPL : u * v * N * L ≤ 2 * x := by
    calc u * v * N * L ≤ (2 * x ^ (1 - 8 * ε)) * x ^ ε :=
          mul_le_mul hP hL hL0.le (by positivity)
      _ = 2 * x ^ (1 - 7 * ε) := by
          rw [mul_assoc, ← rpow_add hx0]; ring_nf
      _ ≤ 2 * x := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc x ^ (1 - 7 * ε) ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx (by linarith)
            _ = x := rpow_one x
  have hu8 : u ≤ 8 * x := by
    have h1 : 1 ≤ 4 * v * N := by nlinarith
    have : u ≤ 4 * (u * v * N) := by nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]
    linarith
  have hMx : M ≤ c₀ * x := by nlinarith
  have hLx : L ≤ x := by
    calc L ≤ x ^ ε := hL
      _ ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = x := rpow_one x
  rw [le_div_iff₀ (by positivity)]
  have e : 2 ^ 7 * u * v ^ 2 * (4 * N ^ 2 * (Ck / x ^ 3) + 8 * N ^ 2 / (u * v)) * (u * M * L) =
      2 ^ 9 * Ck * ((u * v * N) ^ 2 * M * L) / x ^ 3 +
        2 ^ 10 * ((u * v * N * L) * (N * M)) := by
    field_simp
    ring
  rw [e]
  have t1 : (u * v * N) ^ 2 * M * L ≤ (2 * x) ^ 2 * (c₀ * x) * x := by
    have hsq : (u * v * N) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ hP0 hPx 2
    have a2 := mul_le_mul hsq hMx (by linarith) (by positivity)
    exact mul_le_mul a2 hLx hL0.le (by positivity)
  have t2 : (u * v * N * L) * (N * M) ≤ (2 * x) * (c₀ * x) :=
    mul_le_mul hPL hNM (by positivity) (by positivity)
  have t1' : 2 ^ 9 * Ck * ((u * v * N) ^ 2 * M * L) / x ^ 3 ≤ 2 ^ 14 * Ck * c₀ * x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left t1 (by positivity : (0 : ℝ) ≤ 2 ^ 9 * Ck)
    have hx2 : x ^ 4 ≤ x ^ 5 := pow_le_pow_right₀ hx (by norm_num)
    have := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ 2 ^ 11 * Ck * c₀)
    have h5 : 0 ≤ Ck * c₀ * x ^ 5 := by positivity
    have r1 : 2 ^ 9 * Ck * ((2 * x) ^ 2 * (c₀ * x) * x) = 2 ^ 11 * Ck * c₀ * x ^ 4 := by ring
    have r2 : 2 ^ 14 * Ck * c₀ * x ^ 2 * x ^ 3 = 2 ^ 14 * (Ck * c₀ * x ^ 5) := by ring
    have r3 : 2 ^ 11 * Ck * c₀ * x ^ 5 = 2 ^ 11 * (Ck * c₀ * x ^ 5) := by ring
    linarith
  nlinarith

end

end Goldbach1745928.V7.Lichtman
