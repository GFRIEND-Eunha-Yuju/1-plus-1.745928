import Goldbach1745928.V7.Spectral.LargeSieveL7P3

/-!
# L7i: bounding `p3Q` for small moduli

`p3Q Kp N A c L ≤ Cq Kp A · c · N · τ(c)` as soon as `L · c^(A+1) ≤ N^A`
(which holds for `c ≤ N^{1-ε'}`, `L ≤ 2N`, `ε'(A+1) ≥ 2`).
-/

open Finset

namespace Goldbach1745928.V7.Spectral.P3

/-- `σ(c) ≤ c · τ(c)`. -/
lemma sum_divisors_le_mul_card (c : ℕ) :
    (∑ e ∈ c.divisors, (e : ℝ)) ≤ (c : ℝ) * c.divisors.card := by
  rw [mul_comm]
  have := Finset.sum_le_card_nsmul c.divisors (fun e => (e : ℝ)) (c : ℝ) (fun e he => by
    exact_mod_cast Nat.divisor_le he)
  simpa [nsmul_eq_mul] using this

/-- The constant of `p3Q_le`. -/
noncomputable def Cq (Kp : ℝ) (A : ℕ) : ℝ := 3 * Kp ^ (A + 1) + 9 + 6 * Real.sqrt (6 * Kp)

lemma p3Q_le {Kp N : ℝ} {A c L : ℕ} (hKp : 0 < Kp) (hN : 0 < N) (hc : 0 < c)
    (hL : (L : ℝ) * (c : ℝ) ^ (A + 1) ≤ N ^ A) :
    p3Q Kp N A c L ≤ Cq Kp A * c * N * c.divisors.card := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hτ : (1 : ℝ) ≤ c.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hc.ne'⟩
  have hNA : 0 < N ^ A := pow_pos hN A
  have h1 : (L : ℝ) * ((c : ℝ) ^ 2 * (3 * N * Kp * (Kp * c / N) ^ A)) =
      3 * Kp ^ (A + 1) * c * N * ((L : ℝ) * (c : ℝ) ^ (A + 1) / N ^ A) := by
    rw [div_pow, mul_pow]; field_simp; ring
  have h2 : (L : ℝ) * (c : ℝ) ^ (A + 1) / N ^ A ≤ 1 := (div_le_one hNA).mpr hL
  have hσ := sum_divisors_le_mul_card c
  have hs : 0 ≤ Real.sqrt (6 * Kp) := Real.sqrt_nonneg _
  have hcN : 0 < (c : ℝ) * N := mul_pos hcR hN
  unfold p3Q Cq
  rw [h1]
  have e1 : 3 * Kp ^ (A + 1) * c * N * ((L : ℝ) * (c : ℝ) ^ (A + 1) / N ^ A) ≤
      3 * Kp ^ (A + 1) * (c * N) * c.divisors.card := by
    have : 0 ≤ 3 * Kp ^ (A + 1) * (c * N) := by positivity
    calc _ = 3 * Kp ^ (A + 1) * (c * N) * ((L : ℝ) * (c : ℝ) ^ (A + 1) / N ^ A) := by ring
      _ ≤ 3 * Kp ^ (A + 1) * (c * N) * 1 := mul_le_mul_of_nonneg_left h2 this
      _ ≤ _ := mul_le_mul_of_nonneg_left hτ this
  have e2 : 9 * N * (∑ e ∈ c.divisors, (e : ℝ)) ≤ 9 * (c * N) * c.divisors.card := by
    have := mul_le_mul_of_nonneg_left hσ (by positivity : (0 : ℝ) ≤ 9 * N)
    linarith [this]
  have e3 : 6 * (c.divisors.card : ℝ) * (N * c * Real.sqrt (6 * Kp)) =
      6 * Real.sqrt (6 * Kp) * (c * N) * c.divisors.card := by ring
  rw [e3]
  have : (3 * Kp ^ (A + 1) + 9 + 6 * Real.sqrt (6 * Kp)) * c * N * c.divisors.card =
      3 * Kp ^ (A + 1) * (c * N) * c.divisors.card + 9 * (c * N) * c.divisors.card +
        6 * Real.sqrt (6 * Kp) * (c * N) * c.divisors.card := by ring
  rw [this]
  linarith

/-- Sufficient condition for the hypothesis of `p3Q_le`: `c ≤ N^{1-ε'}`, `L ≤ 2N`,
`ε'(A+1) ≥ 3`, `ε' ≤ 1`, `N ≥ 2`. -/
lemma p3_small_cond {N ε : ℝ} {A c L : ℕ} (hN : 2 ≤ N) (hε1 : ε ≤ 1)
    (hεA : 3 ≤ ε * (A + 1)) (hc : (c : ℝ) ≤ N ^ (1 - ε)) (hL : (L : ℝ) ≤ 2 * N) :
    (L : ℝ) * (c : ℝ) ^ (A + 1) ≤ N ^ A := by
  have hN0 : 0 < N := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hA2 : 2 ≤ A := by
    by_contra h; push Not at h
    have : (A : ℝ) + 1 ≤ 2 := by
      have : (A : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp h
      linarith
    nlinarith
  obtain ⟨B, rfl⟩ : ∃ B, A = B + 2 := ⟨A - 2, by omega⟩
  have hpow : (c : ℝ) ^ (B + 2 + 1) ≤ N ^ ((1 - ε) * (B + 2 + 1 : ℕ)) := by
    rw [Real.rpow_mul hN0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ hc0 hc _
  have hexp : (1 - ε) * ((B + 2 + 1 : ℕ) : ℝ) ≤ (B : ℕ) := by push_cast at hεA ⊢; nlinarith
  have hpow2 : N ^ ((1 - ε) * (B + 2 + 1 : ℕ)) ≤ N ^ B := by
    rw [← Real.rpow_natCast N B]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  have hB : 0 ≤ N ^ B := by positivity
  calc (L : ℝ) * (c : ℝ) ^ (B + 2 + 1) ≤ (2 * N) * N ^ B :=
        mul_le_mul hL (hpow.trans hpow2) (by positivity) (by positivity)
    _ ≤ N * N * N ^ B := by
        apply mul_le_mul_of_nonneg_right _ hB; nlinarith
    _ = N ^ (B + 2) := by ring

end Goldbach1745928.V7.Spectral.P3
