import Mathlib

/-!
# BDH helpers: the final real-number bookkeeping
-/

namespace Goldbach1745928.V7.Lichtman

/-- Parameter bookkeeping for BDH: with `T ≍ y L²`, the two contributions are
`≪ N²/y + S N L²`. -/
lemma bdh_arith {L y T X1 X2 I Sn S N κ c : ℝ} {k : ℕ} (hL : 1 ≤ L) (hy : 0 < y)
    (hT1 : y * L ^ 2 ≤ T) (hT2 : T ≤ 2 * y * L ^ 2) (hX1 : 0 ≤ X1)
    (hX1' : X1 ≤ (2 * L) ^ (2 * k)) (hX2 : 0 ≤ X2) (hX2' : X2 ≤ (2 * L) ^ 2)
    (hI : 0 ≤ I) (hI' : I ≤ 2 * N) (hSn : 0 ≤ Sn) (hSn' : Sn ≤ S) (hc : 0 ≤ c) :
    T ^ 3 * (κ * N / (y ^ 2 * L ^ (4 + k))) ^ 2 * X1 + c * (Sn + I / T) * I * X2 ≤
      (8 * 2 ^ (2 * k) * κ ^ 2 + 16 * c) * N ^ 2 / y + 8 * c * S * N * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hyL : 0 < y * L ^ 2 := by positivity
  have hT0 : 0 < T := lt_of_lt_of_le hyL hT1
  have hN : 0 ≤ N := by linarith
  have e1 : T ^ 3 * (κ * N / (y ^ 2 * L ^ (4 + k))) ^ 2 * X1 ≤
      (2 * y * L ^ 2) ^ 3 * (κ * N / (y ^ 2 * L ^ (4 + k))) ^ 2 * (2 * L) ^ (2 * k) := by
    have h3 : T ^ 3 ≤ (2 * y * L ^ 2) ^ 3 := pow_le_pow_left₀ hT0.le hT2 3
    have hsq : 0 ≤ (κ * N / (y ^ 2 * L ^ (4 + k))) ^ 2 := sq_nonneg _
    calc _ ≤ (2 * y * L ^ 2) ^ 3 * (κ * N / (y ^ 2 * L ^ (4 + k))) ^ 2 * X1 := by
          gcongr
      _ ≤ _ := by gcongr
  have e2 : (2 * y * L ^ 2) ^ 3 * (κ * N / (y ^ 2 * L ^ (4 + k))) ^ 2 * (2 * L) ^ (2 * k) =
      8 * 2 ^ (2 * k) * κ ^ 2 * N ^ 2 / (y * L ^ 2) := by
    field_simp
    ring
  have e3 : 8 * 2 ^ (2 * k) * κ ^ 2 * N ^ 2 / (y * L ^ 2) ≤
      8 * 2 ^ (2 * k) * κ ^ 2 * N ^ 2 / y := by
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    apply div_le_div_of_nonneg_left (by positivity) hy
    nlinarith
  have f1 : I / T ≤ 2 * N / (y * L ^ 2) := div_le_div₀ (by positivity) hI' hyL hT1
  have f2 : c * (Sn + I / T) * I * X2 ≤ c * (S + 2 * N / (y * L ^ 2)) * (2 * N) * (2 * L) ^ 2 := by
    have h1 : 0 ≤ S + 2 * N / (y * L ^ 2) :=
      add_nonneg (le_trans hSn hSn') (div_nonneg (by linarith) hyL.le)
    gcongr
  have f3 : c * (S + 2 * N / (y * L ^ 2)) * (2 * N) * (2 * L) ^ 2 =
      8 * c * S * N * L ^ 2 + 16 * c * N ^ 2 / y := by
    field_simp
    ring
  have : 8 * 2 ^ (2 * k) * κ ^ 2 * N ^ 2 / y + 16 * c * N ^ 2 / y =
      (8 * 2 ^ (2 * k) * κ ^ 2 + 16 * c) * N ^ 2 / y := by ring
  linarith [e1, e2, e3, f2, f3]

end Goldbach1745928.V7.Lichtman
