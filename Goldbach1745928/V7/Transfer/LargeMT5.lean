import Goldbach1745928.V7.Transfer.LargeMT4

/-!
# V7 §3.8 (`medium_term`), part 5: numerical bounds

Elementary real inequalities for the boundary, truncation and cell sums.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- The square-root bound. -/
theorem mt_sqrt_bnd {Cc c₀ ℓ N x E : ℝ} {e b : ℕ} (hCc : 0 ≤ Cc) (hc₀ : 0 ≤ c₀) (hℓ : 1 ≤ ℓ)
    (hN : 0 ≤ N) (hx : x ≤ c₀ * N / ℓ ^ (e + 2 * (b + 12))) (hE0 : 0 ≤ E)
    (hE : E ≤ 2 * ℓ) :
    Cc * ℓ ^ 12 * Real.sqrt (x * (12 * N * E ^ e)) ≤ (12 + c₀) * 2 ^ e * Cc * N / ℓ ^ b := by
  have hℓ0 : 0 < ℓ := by linarith
  set P := ℓ ^ (b + 12) with hP
  have hP0 : 0 < P := by positivity
  have hpow : ℓ ^ (e + 2 * (b + 12)) = ℓ ^ e * P ^ 2 := by rw [hP, pow_add, ← pow_mul, mul_comm 2]
  have hEe : E ^ e ≤ 2 ^ e * ℓ ^ e := by rw [← mul_pow]; exact pow_le_pow_left₀ hE0 hE e
  have h2e : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have hsq : x * (12 * N * E ^ e) ≤ ((12 + c₀) * 2 ^ e * N / P) ^ 2 := by
    rw [hpow] at hx
    calc x * (12 * N * E ^ e) ≤ (c₀ * N / (ℓ ^ e * P ^ 2)) * (12 * N * (2 ^ e * ℓ ^ e)) :=
          mul_le_mul hx (by gcongr) (by positivity) (by positivity)
      _ = 12 * c₀ * 2 ^ e * N ^ 2 / P ^ 2 := by field_simp
      _ ≤ _ := by
          rw [div_pow]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h1 : 12 * c₀ * 2 ^ e ≤ ((12 + c₀) * 2 ^ e) ^ 2 := by
            have : 12 * c₀ ≤ (12 + c₀) ^ 2 := by nlinarith
            rw [mul_pow]
            calc 12 * c₀ * 2 ^ e ≤ (12 + c₀) ^ 2 * 2 ^ e :=
                  mul_le_mul_of_nonneg_right this (by positivity)
              _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          rw [mul_pow (_ * _) N]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hs : Real.sqrt (x * (12 * N * E ^ e)) ≤ (12 + c₀) * 2 ^ e * N / P :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  calc Cc * ℓ ^ 12 * Real.sqrt (x * (12 * N * E ^ e)) ≤
        Cc * ℓ ^ 12 * ((12 + c₀) * 2 ^ e * N / P) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [hP, pow_add]; field_simp

/-- The boundary set size. -/
theorem mt_bcard_le {u Mc R t lo₂ t₂ N : ℕ} {V : ℝ} (hu : 0 < u) (hMc : 0 < Mc) (h2u : 2 * u = R)
    (ht : 2 ≤ t) (hlo₂ : 1 ≤ lo₂) (hN : (t - 1) * (t₂ - 1) < N) (hV : 0 < V)
    (huV : V ≤ u) (hMcV : V ≤ Mc) :
    (2 * ((R / Mc + 1) * t / u : ℕ) * (t₂ - lo₂ : ℕ) : ℝ) ≤ 12 * N / V := by
  set s := R / Mc + 1
  set w := s * t / u
  have key : w * u * (t₂ - lo₂) ≤ 2 * s * N := by
    have h1 : w * u ≤ s * t := Nat.div_mul_le_self _ _
    have h2 : t₂ - lo₂ ≤ t₂ - 1 := by omega
    calc w * u * (t₂ - lo₂) ≤ s * t * (t₂ - 1) := Nat.mul_le_mul h1 h2
      _ ≤ s * (2 * (t - 1)) * (t₂ - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2 * s * ((t - 1) * (t₂ - 1)) := by ring
      _ ≤ 2 * s * N := Nat.mul_le_mul_left _ hN.le
  have keyR : (w : ℝ) * (t₂ - lo₂ : ℕ) * u ≤ 2 * s * N := by
    have : ((w * u * (t₂ - lo₂) : ℕ) : ℝ) ≤ ((2 * s * N : ℕ) : ℝ) := by exact_mod_cast key
    push_cast at this ⊢; linarith
  have hs : (s : ℝ) ≤ 2 * u / Mc + 1 := by
    have : ((R / Mc : ℕ) : ℝ) ≤ (R : ℝ) / Mc := Nat.cast_div_le
    have hR : (R : ℝ) = 2 * u := by rw [← h2u]; push_cast; ring
    rw [hR] at this
    simp only [s]; push_cast; linarith
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have hMc0 : (0 : ℝ) < Mc := by exact_mod_cast hMc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h3 : (w : ℝ) * (t₂ - lo₂ : ℕ) ≤ 2 * (2 * u / Mc + 1) * N / u := by
    rw [le_div_iff₀ hu0]
    exact keyR.trans (by gcongr)
  have h4 : 2 * (2 * (u : ℝ) / Mc + 1) * N / u = 4 * N / Mc + 2 * N / u := by
    field_simp; ring
  have h5 : 4 * (N : ℝ) / Mc ≤ 4 * N / V := div_le_div_of_nonneg_left (by positivity) hV hMcV
  have h6 : 2 * (N : ℝ) / u ≤ 2 * N / V := div_le_div_of_nonneg_left (by positivity) hV huV
  have h7 : 4 * (N : ℝ) / V + 2 * N / V = 6 * N / V := by ring
  calc (2 * (w : ℕ) * (t₂ - lo₂ : ℕ) : ℝ) = 2 * ((w : ℝ) * (t₂ - lo₂ : ℕ)) := by ring
    _ ≤ 2 * (6 * N / V) := by linarith
    _ = 12 * N / V := by ring

end Goldbach1745928.V7.Transfer
