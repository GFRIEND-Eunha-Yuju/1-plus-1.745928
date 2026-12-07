import Goldbach1745928.V7.Lichtman.DispersionL46Support

/-!
# Lemma 4.6, step 9: exponent bookkeeping

`#cells · 2B·3(12π²T² + 14πT + 1) ≤ 6|K₁|C₂ · N²/(Qx^{ε/4})` when `#cells ≤ x^{ε/100}`,
`B = |K₁|N²/(Qx^{9ε/10})` and `T ≤ 128x^{ε/1000}(c₀x^{ε/4}+3)`:
the exponent is `ε/100 + 2(ε/1000 + ε/4) - 9ε/10 = -0.388ε ≤ -ε/4`.
-/

namespace Goldbach1745928.V7.Lichtman

open Real

noncomputable section

/-- The constant `C₂ = 12π²A² + 14πA + 1`, `A = 128(c₀+3)`. -/
def C46 (c₀ : ℝ) : ℝ := 12 * π ^ 2 * (128 * (c₀ + 3)) ^ 2 + 14 * π * (128 * (c₀ + 3)) + 1

theorem final46 {x ε K₁ c₀ N Q T card : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hc₀ : 1 ≤ c₀)
    (hT0 : 0 ≤ T) (hT : T ≤ 128 * x ^ (ε / 1000) * (c₀ * x ^ (ε / 4) + 3))
    (_hcard0 : 0 ≤ card) (hcard : card ≤ x ^ (ε / 100)) (hQ : 0 < Q) :
    card * (2 * (|K₁| * N ^ 2 / (Q * x ^ (9 * ε / 10)) *
        (3 * (12 * π ^ 2 * T ^ 2 + 14 * π * T + 1)))) ≤
      6 * |K₁| * C46 c₀ * N ^ 2 / (Q * x ^ (ε / 4)) := by
  have hx0 : 0 < x := by linarith
  have hp := Real.pi_pos
  set y := x ^ (ε / 1000 + ε / 4) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hx (by positivity)
  have h4 : 1 ≤ x ^ (ε / 4) := Real.one_le_rpow hx (by positivity)
  set A := 128 * (c₀ + 3)
  have hTA : T ≤ A * y := by
    rw [hy, Real.rpow_add hx0]
    calc T ≤ 128 * x ^ (ε / 1000) * (c₀ * x ^ (ε / 4) + 3) := hT
      _ ≤ 128 * x ^ (ε / 1000) * (c₀ * x ^ (ε / 4) + 3 * x ^ (ε / 4)) := by gcongr; linarith
      _ = A * (x ^ (ε / 1000) * x ^ (ε / 4)) := by simp only [A]; ring
  have hA : 0 ≤ A := by simp only [A]; linarith
  have hpoly : 12 * π ^ 2 * T ^ 2 + 14 * π * T + 1 ≤ C46 c₀ * y ^ 2 := by
    unfold C46
    have e1 : T ^ 2 ≤ A ^ 2 * y ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hT0 hTA 2
    have e2 : T ≤ A * y ^ 2 := hTA.trans (by nlinarith)
    have e3 : (1 : ℝ) ≤ y ^ 2 := by nlinarith
    have : 12 * π ^ 2 * T ^ 2 ≤ 12 * π ^ 2 * (A ^ 2 * y ^ 2) := by gcongr
    have : 14 * π * T ≤ 14 * π * (A * y ^ 2) := by gcongr
    nlinarith
  have hC : 0 ≤ C46 c₀ := by unfold C46; positivity
  have hxe : 0 < x ^ (9 * ε / 10) := Real.rpow_pos_of_pos hx0 _
  have hxq : 0 < x ^ (ε / 4) := Real.rpow_pos_of_pos hx0 _
  have hpow : x ^ (ε / 100) * y ^ 2 / x ^ (9 * ε / 10) ≤ 1 / x ^ (ε / 4) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0,
      ← Real.rpow_sub hx0, one_div, ← Real.rpow_neg hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; nlinarith)
  calc card * (2 * (|K₁| * N ^ 2 / (Q * x ^ (9 * ε / 10)) *
        (3 * (12 * π ^ 2 * T ^ 2 + 14 * π * T + 1))))
      ≤ x ^ (ε / 100) * (2 * (|K₁| * N ^ 2 / (Q * x ^ (9 * ε / 10)) *
        (3 * (C46 c₀ * y ^ 2)))) := by
        gcongr
    _ = 6 * |K₁| * C46 c₀ * N ^ 2 / Q * (x ^ (ε / 100) * y ^ 2 / x ^ (9 * ε / 10)) := by
        field_simp; ring
    _ ≤ 6 * |K₁| * C46 c₀ * N ^ 2 / Q * (1 / x ^ (ε / 4)) := by gcongr
    _ = _ := by field_simp

end

end Goldbach1745928.V7.Lichtman
