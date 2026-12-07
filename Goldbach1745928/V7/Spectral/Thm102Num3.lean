import Goldbach1745928.V7.Spectral.Thm102Num2

/-!
# Spectral layer, Theorem 10.2: absorbing logarithms (owner: yuju)

`one_add_abs_log_le`: `1 + |log y| ≤ (1 + 1/ε)(y^ε + y^{-ε})` for `y > 0`, `ε > 0`.
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma one_add_abs_log_le {y ε : ℝ} (hy : 0 < y) (hε : 0 < ε) :
    1 + |Real.log y| ≤ (1 + 1 / ε) * (y ^ ε + y ^ (-ε)) := by
  have h1 : 0 < y ^ ε := Real.rpow_pos_of_pos hy ε
  have h2 : 0 < y ^ (-ε) := Real.rpow_pos_of_pos hy _
  have hsum : 1 ≤ y ^ ε + y ^ (-ε) := by
    rcases le_or_gt 1 y with h | h
    · linarith [Real.one_le_rpow h hε.le]
    · have : 1 ≤ y ^ (-ε) := by
        rw [Real.rpow_neg hy.le]
        exact one_le_inv₀ h1 |>.mpr (Real.rpow_le_one hy.le h.le hε.le)
      linarith
  have hlog : |Real.log y| ≤ (y ^ ε + y ^ (-ε)) / ε := by
    rcases le_or_gt 1 y with h | h
    · rw [abs_of_nonneg (Real.log_nonneg h)]
      have := Real.log_le_rpow_div hy.le hε
      have : y ^ ε / ε ≤ (y ^ ε + y ^ (-ε)) / ε := by gcongr; linarith
      linarith
    · rw [abs_of_neg (Real.log_neg hy h), ← Real.log_inv]
      have := Real.log_le_rpow_div (inv_pos.mpr hy).le hε
      rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le] at this
      have : y ^ (-ε) / ε ≤ (y ^ ε + y ^ (-ε)) / ε := by gcongr; linarith
      linarith
  calc 1 + |Real.log y| ≤ (y ^ ε + y ^ (-ε)) + (y ^ ε + y ^ (-ε)) / ε := by linarith
    _ = (1 + 1 / ε) * (y ^ ε + y ^ (-ε)) := by field_simp

end Thm102S

end Goldbach1745928.V7.Spectral
