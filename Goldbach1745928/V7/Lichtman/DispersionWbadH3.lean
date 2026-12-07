import Goldbach1745928.V7.Lichtman.DispersionWbadH2

/-!
# `LeafWbad`, step 3: the sum over `n₁, n₂` for fixed `ℓ, m` (`T`-split)

`τ₁²τ₂² ≤ T⁴ + τ₁³τ₂³/T ≤ T⁴ + (τ₁⁶ + τ₂⁶)/(2T)` (`T ≥ 1`); the `T⁴` part carries `wbBad`
and is counted by `wbH_card_bad`, the other part only `ℓ ∣ Xᵢ`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wbH_split_le {T u v : ℝ} (hT : 1 ≤ T) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ 2 * v ^ 2 ≤ T ^ 4 + (u ^ 6 + v ^ 6) / (2 * T) := by
  have hT0 : 0 < T := by linarith
  set w := u * v with hw
  have hw0 : 0 ≤ w := mul_nonneg hu hv
  have h3 : w ^ 3 ≤ (u ^ 6 + v ^ 6) / 2 := by
    rw [hw]; nlinarith [sq_nonneg (u ^ 3 - v ^ 3), pow_nonneg hu 3, pow_nonneg hv 3]
  have key : w ^ 2 ≤ T ^ 4 + w ^ 3 / T := by
    by_cases h : w ≤ T ^ 2
    · have : w ^ 2 ≤ T ^ 4 := by nlinarith
      have : 0 ≤ w ^ 3 / T := by positivity
      linarith
    · push Not at h
      have hwT : T ≤ w := by nlinarith
      have : w ^ 2 ≤ w ^ 3 / T := by
        rw [le_div_iff₀ hT0]; nlinarith [sq_nonneg w]
      have : 0 ≤ T ^ 4 := by positivity
      linarith
  have e : u ^ 2 * v ^ 2 = w ^ 2 := by rw [hw]; ring
  rw [e]
  calc w ^ 2 ≤ T ^ 4 + w ^ 3 / T := key
    _ ≤ T ^ 4 + ((u ^ 6 + v ^ 6) / 2) / T := by gcongr
    _ = _ := by rw [div_div]

def wbAI (a : ℤ) (ℓ m n : ℕ) : ℝ := if wbA a ℓ m n then 1 else 0

theorem wbH_G_le {z N Cl x T : ℝ} (hT : 1 ≤ T) (a : ℤ) (ℓ m n₁ n₂ : ℕ) :
    wbG z N Cl x a ℓ m n₁ n₂ ≤
      T ^ 4 * (wbAI a ℓ m n₁ * (if wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then 1 else 0)) +
      (wbAI a ℓ m n₁ * wbAI a ℓ m n₂) * ((wbD a m n₁ ^ 6 + wbD a m n₂ ^ 6) / (2 * T)) := by
  have hT0 : 0 < T := by linarith
  have d1 := wbD_nonneg a m n₁; have d2 := wbD_nonneg a m n₂
  unfold wbG wbAI
  by_cases h1 : wbA a ℓ m n₁ <;> by_cases h2 : wbA a ℓ m n₂ <;>
    by_cases h3 : wbBad z N Cl x a ℓ m n₁ n₂ <;> simp only [h1, h2, h3, and_self, and_true,
      and_false, if_true, if_false, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add,
      le_refl]
  · exact wbH_split_le hT d1 d2
  · positivity

theorem wbH_lm_le {N z Cl x T Ω : ℝ} (hN : 0 ≤ N) (hz : 0 < z) (hw : 0 ≤ N / Real.log x ^ Cl)
    (hT : 1 ≤ T) {a : ℤ} {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hΩ0 : 0 ≤ Ω)
    (hΩ : ∀ n ∈ dyadic N, wbA a ℓ m n →
      ((wbX a m n).natAbs.primeFactors.card : ℝ) + (n.primeFactors.card : ℝ) ≤ Ω) :
    ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wbG z N Cl x a ℓ m n₁ n₂ ≤
      T ^ 4 * ((N / ℓ + 1) * (Ω * (N / (ℓ * z) + 1) + (2 * (N / Real.log x ^ Cl) / ℓ + 1))) +
      (N / ℓ + 1) / T * ∑ n ∈ dyadic N, wbAI a ℓ m n * wbD a m n ^ 6 := by
  have hT0 : 0 < T := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set V := Ω * (N / (ℓ * z) + 1) + (2 * (N / Real.log x ^ Cl) / ℓ + 1) with hV
  set I := wbAI a ℓ m with hI
  have hI0 : ∀ n, 0 ≤ I n := fun n => by simp only [hI, wbAI]; split_ifs <;> norm_num
  have hcardA : ∑ n ∈ dyadic N, I n ≤ N / ℓ + 1 := by
    have := wbH_card_A hN (a := a) (m := m) hℓ
    simp only [hI, wbAI]; rw [sum_boole]; exact this
  -- the bad part
  have hbad : ∀ n₁ ∈ dyadic N, I n₁ * ∑ n₂ ∈ dyadic N,
      (if wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then (1 : ℝ) else 0) ≤ I n₁ * V := by
    intro n₁ hn₁
    by_cases hA : wbA a ℓ m n₁
    · apply mul_le_mul_of_nonneg_left _ (hI0 n₁)
      rw [sum_boole]
      have hn0 : n₁ ≠ 0 := by
        have := (mem_dyadic hN).mp hn₁; intro h; rw [h] at this; simp at this; linarith
      have hc := wbH_card_bad hN hz Cl x hw hℓ hA hn0
      have hΩ' := hΩ n₁ hn₁ hA
      have : 0 ≤ N / (ℓ * z) + 1 := by positivity
      calc _ ≤ _ := hc
        _ ≤ V := by rw [hV]; nlinarith
    · simp [hI, wbAI, hA]
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  set D6 : ℕ → ℝ := fun n => wbD a m n ^ 6 with hD6
  set SA := ∑ n ∈ dyadic N, I n
  set S6 := ∑ n ∈ dyadic N, I n * D6 n
  have hS6 : 0 ≤ S6 := sum_nonneg fun n _ => mul_nonneg (hI0 n) (by simp only [hD6]; positivity)
  have hSA : 0 ≤ SA := sum_nonneg fun n _ => hI0 n
  have e : ∀ n₁ n₂, I n₁ * I n₂ * ((wbD a m n₁ ^ 6 + wbD a m n₂ ^ 6) / (2 * T)) =
      (1 / (2 * T)) * ((I n₁ * D6 n₁) * I n₂) + (1 / (2 * T)) * (I n₁ * (I n₂ * D6 n₂)) := by
    intro n₁ n₂; simp only [hD6]; ring
  calc _ ≤ ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, (T ^ 4 * (I n₁ *
          (if wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then 1 else 0)) +
        (I n₁ * I n₂) * ((wbD a m n₁ ^ 6 + wbD a m n₂ ^ 6) / (2 * T))) :=
        sum_le_sum fun n₁ _ => sum_le_sum fun n₂ _ => wbH_G_le hT a ℓ m n₁ n₂
    _ = T ^ 4 * ∑ n₁ ∈ dyadic N, I n₁ * ∑ n₂ ∈ dyadic N,
          (if wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then (1 : ℝ) else 0) +
        ((1 / (2 * T)) * (S6 * SA) + (1 / (2 * T)) * (SA * S6)) := by
        simp only [S6, SA, sum_add_distrib, e, ← mul_sum, sum_mul_sum]
    _ ≤ T ^ 4 * ∑ n₁ ∈ dyadic N, I n₁ * V + ((1 / (2 * T)) * (S6 * (N / ℓ + 1)) +
          (1 / (2 * T)) * ((N / ℓ + 1) * S6)) := by
        have hT2 : 0 ≤ 1 / (2 * T) := by positivity
        refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum hbad) (by positivity)) ?_
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hT2) (mul_le_mul_of_nonneg_left ?_ hT2)
        · exact mul_le_mul_of_nonneg_left hcardA hS6
        · exact mul_le_mul_of_nonneg_right hcardA hS6
    _ = T ^ 4 * (SA * V) + (N / ℓ + 1) / T * S6 := by
        rw [← sum_mul]; field_simp; ring
    _ ≤ _ := by
        gcongr

-- PLACEHOLDER_H3
end

end Goldbach1745928.V7.Lichtman
