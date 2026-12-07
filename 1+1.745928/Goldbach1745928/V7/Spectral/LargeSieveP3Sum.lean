import Mathlib

/-!
# P3 leaf: elementary sums for the diagonal (spec1)

`∑_{1 ≤ n ≤ L} min(X, Y/n²) ≤ 3√(XY) + X`, and the symmetric `ℤ`-version.
-/

open Finset

namespace Goldbach1745928.V7.Spectral.P3

lemma sum_min_inv_sq {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (L : ℕ) :
    ∑ n ∈ Icc 1 L, min X (Y / (n : ℝ) ^ 2) ≤ 3 * Real.sqrt (X * Y) + X := by
  rcases hY.eq_or_lt with hY0 | hYp
  · subst hY0
    simp only [zero_div, min_eq_right hX.le, sum_const_zero]
    positivity
  set s := Real.sqrt (Y / X) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (div_pos hYp hX)
  have hsX : s * X = Real.sqrt (X * Y) := by
    have : Real.sqrt (X * Y) = Real.sqrt (Y / X * X ^ 2) := by congr 1; field_simp
    rw [this, Real.sqrt_mul (div_pos hYp hX).le, Real.sqrt_sq hX.le]
  have hsY : Y / s = Real.sqrt (X * Y) := by
    have : Y = s * s * X := by rw [hs, Real.mul_self_sqrt (div_pos hYp hX).le]; field_simp
    rw [div_eq_iff hs0.ne', ← hsX, this]; ring
  set T := ⌈s⌉₊
  have hT : s ≤ T := Nat.le_ceil s
  have hT' : (T : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0.le
  rw [← sum_filter_add_sum_filter_not (Icc 1 L) (fun n => n ≤ T)]
  have h1 : ∑ n ∈ (Icc 1 L).filter (fun n => n ≤ T), min X (Y / (n : ℝ) ^ 2) ≤ T * X := by
    refine (sum_le_sum fun n _ => min_le_left X _).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hX.le
    have : ((Icc 1 L).filter (fun n => n ≤ T)).card ≤ T := by
      calc _ ≤ (Icc 1 T).card := card_le_card fun n hn => by
              simp only [mem_filter, mem_Icc] at hn ⊢; omega
        _ = T := by simp
    exact_mod_cast this
  have h2 : ∑ n ∈ (Icc 1 L).filter (fun n => ¬ n ≤ T), min X (Y / (n : ℝ) ^ 2) ≤
      Y * (2 / ((T : ℝ) + 1)) := by
    refine (sum_le_sum fun n _ => min_le_right X _).trans ?_
    have hsub : (Icc 1 L).filter (fun n => ¬ n ≤ T) ⊆ Ioo T (L + 1) := fun n hn => by
      simp only [mem_filter, mem_Icc, mem_Ioo] at hn ⊢; omega
    calc ∑ n ∈ (Icc 1 L).filter (fun n => ¬ n ≤ T), Y / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Ioo T (L + 1), Y / (n : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = Y * ∑ n ∈ Ioo T (L + 1), ((n : ℝ) ^ 2)⁻¹ := by
          rw [mul_sum]; rfl
      _ ≤ Y * (2 / ((T : ℝ) + 1)) := mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) hY
  have h3 : Y * (2 / ((T : ℝ) + 1)) ≤ 2 * Real.sqrt (X * Y) := by
    rw [← hsY, mul_div_assoc', div_le_iff₀ (by positivity)]
    have : Y * 2 * s ≤ 2 * Y * (T + 1) := by nlinarith
    calc Y * 2 = Y * 2 * s / s := by field_simp
      _ ≤ 2 * Y * (T + 1) / s := div_le_div_of_nonneg_right this hs0.le
      _ = 2 * (Y / s) * (T + 1) := by ring
  have h4 : (T : ℝ) * X ≤ Real.sqrt (X * Y) + X := by
    rw [← hsX]; nlinarith
  linarith

/-- Symmetric version over `t ∈ [-L, L]` for an even weight. -/
lemma sum_Icc_sym (g : ℕ → ℝ) (L : ℕ) :
    ∑ t ∈ Icc (-(L : ℤ)) L, g t.natAbs ≤ g 0 + 2 * ∑ n ∈ Icc 1 L, g n := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hI : Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) =
        insert (((L + 1 : ℕ) : ℤ)) (insert (-((L + 1 : ℕ) : ℤ)) (Icc (-(L : ℤ)) L)) := by
      ext t; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [hI, sum_insert (by simp; omega), sum_insert (by simp), sum_Icc_succ_top (by omega)]
    have e1 : ((L + 1 : ℕ) : ℤ).natAbs = L + 1 := by omega
    have e2 : (-((L + 1 : ℕ) : ℤ)).natAbs = L + 1 := by omega
    rw [e1, e2]
    linarith

end Goldbach1745928.V7.Spectral.P3
