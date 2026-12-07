import Goldbach1745928.V7.Lichtman.DispersionWbadH4

/-!
# `LeafWbad`, step 5: the final algebra (abstract reals)
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

theorem wbH_alg {P M N x L z T Y G LC S9 C9 c₀ : ℝ}
    (hP : 0 < P) (hM : 0 < M) (hN : 0 < N) (hL : 1 ≤ L) (hz : 0 < z) (hT : 0 < T)
    (hY : 0 ≤ Y) (hG : 0 < G) (hLC : 0 < LC) (hC9 : 0 ≤ C9)
    (h1 : 384 * L * Y * G ≤ z) (h2 : 432 * L * Y * G * P ≤ N) (h3 : Y * G ≤ LC)
    (hPN : P ≤ N) (h4 : S9 ≤ C9 * (M * N) * (T / G)) (hx : M * N ≤ c₀ * x) (_hc₀ : 1 ≤ c₀) :
    24 * (P * M) * (Y * ((N / P + 1) * (8 * L * (N / (P * z) + 1) + (2 * (N / LC) / P + 1)))) +
      (N / P + 1) / T * S9 ≤ c₀ ^ 2 * (98 + 2 * C9) * x ^ 2 / (P * M * G) := by
  have hNP : N / P + 1 ≤ 2 * N / P := by
    rw [div_add_one hP.ne', div_le_div_iff_of_pos_right hP]; linarith
  have hNP0 : 0 ≤ N / P + 1 := by positivity
  set B := M * N ^ 2 / (P * G) with hB
  have hB0 : 0 < B := by positivity
  have hMN : 0 < M * N := by positivity
  have hF : 0 ≤ M * N ^ 2 / P := by positivity
  have t1 : 24 * (P * M) * (Y * ((2 * N / P) * (8 * L * (N / (P * z))))) ≤ B := by
    have e1 : 24 * (P * M) * (Y * ((2 * N / P) * (8 * L * (N / (P * z))))) =
        (M * N ^ 2 / P) * (384 * L * Y / z) := by field_simp; ring
    have e2 : B = (M * N ^ 2 / P) * (1 / G) := by rw [hB]; field_simp
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ hF
    rw [div_le_div_iff₀ hz hG]; linarith
  have t2 : 24 * (P * M) * (Y * ((2 * N / P) * (8 * L + 1))) ≤ B := by
    have e1 : 24 * (P * M) * (Y * ((2 * N / P) * (8 * L + 1))) =
        (M * N) * (48 * Y * (8 * L + 1)) := by field_simp; ring
    have e2 : B = (M * N) * (N / (P * G)) := by rw [hB]; field_simp
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ hMN.le
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have t3 : 24 * (P * M) * (Y * ((2 * N / P) * (2 * (N / LC) / P))) ≤ 96 * B := by
    have e1 : 24 * (P * M) * (Y * ((2 * N / P) * (2 * (N / LC) / P))) =
        (M * N ^ 2 / P) * (96 * Y / LC) := by field_simp; ring
    have e2 : 96 * B = (M * N ^ 2 / P) * (96 / G) := by rw [hB]; field_simp
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ hF
    rw [div_le_div_iff₀ hLC hG]; nlinarith
  have t4 : (2 * N / P) / T * S9 ≤ 2 * C9 * B := by
    calc (2 * N / P) / T * S9 ≤ (2 * N / P) / T * (C9 * (M * N) * (T / G)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * C9 * B := by rw [hB]; field_simp
  have hS9 : 0 ≤ S9 ∨ S9 < 0 := le_or_gt 0 S9
  have hfin : B ≤ c₀ ^ 2 * x ^ 2 / (P * M * G) := by
    rw [hB, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (M * N) ^ 2 ≤ (c₀ * x) ^ 2 := pow_le_pow_left₀ hMN.le hx 2
    have hPG : 0 < P * G := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hPG.le]
  have hz1 : 0 ≤ N / (P * z) := by positivity
  have hLC1 : 0 ≤ 2 * (N / LC) / P := by positivity
  have hin : 0 ≤ 8 * L * (N / (P * z) + 1) + (2 * (N / LC) / P + 1) := by positivity
  have step1 : 24 * (P * M) * (Y * ((N / P + 1) * (8 * L * (N / (P * z) + 1) +
      (2 * (N / LC) / P + 1)))) ≤ 24 * (P * M) * (Y * ((2 * N / P) * (8 * L * (N / (P * z) + 1) +
      (2 * (N / LC) / P + 1)))) := by gcongr
  have e : 24 * (P * M) * (Y * ((2 * N / P) * (8 * L * (N / (P * z) + 1) +
      (2 * (N / LC) / P + 1)))) = 24 * (P * M) * (Y * ((2 * N / P) * (8 * L * (N / (P * z))))) +
      24 * (P * M) * (Y * ((2 * N / P) * (8 * L + 1))) +
      24 * (P * M) * (Y * ((2 * N / P) * (2 * (N / LC) / P))) := by ring
  rcases hS9 with hS | hS
  · have step2 : (N / P + 1) / T * S9 ≤ (2 * N / P) / T * S9 := by gcongr
    calc _ ≤ (98 + 2 * C9) * B := by linarith [step1, step2, e, t1, t2, t3, t4]
      _ ≤ (98 + 2 * C9) * (c₀ ^ 2 * x ^ 2 / (P * M * G)) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = _ := by ring
  · have step2 : (N / P + 1) / T * S9 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hS.le
    have : 0 ≤ 2 * C9 * B := by positivity
    calc _ ≤ (98 + 2 * C9) * B := by linarith [step1, step2, e, t1, t2, t3, t4]
      _ ≤ (98 + 2 * C9) * (c₀ ^ 2 * x ^ 2 / (P * M * G)) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = _ := by ring

end

end Goldbach1745928.V7.Lichtman
