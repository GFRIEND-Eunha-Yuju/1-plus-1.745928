import Goldbach1745928.V7.Lichtman.DispersionWmAux7
import Goldbach1745928.V7.Lichtman.DispersionBDH

/-!
# `LeafWmain` helpers VIII: the BDH main term with multiplicities

`Σ_{q,e,f} V(qef) ≤ T Σ_{ℓ ≤ Y} V(ℓ) + T⁻¹ Σ_{ℓ ≤ Y} τ(ℓ)⁶ V(ℓ)` (`wm_mult_le`), and with BDH
(`wm_main_le`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wm_mult_count_le (A B C : Finset ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, (if q * (e * f) = ℓ then (1 : ℝ) else 0) ≤
      (ℓ.divisors.card : ℝ) ^ 3 := by
  have := wb_sum_triple_le A B C (ℓ : ℤ) zero_le_one
    (fun q e f => if q * (e * f) = ℓ then (1 : ℝ) else 0) (by
      intro q _ e _ f _
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨by rw [h1], by exact_mod_cast (show ℓ ≠ 0 by omega)⟩ h2
      · norm_num
      · norm_num)
  simpa using this

theorem wm_le_T_add {w T : ℝ} (_hw : 0 ≤ w) (hT : 0 < T) : w ≤ T + w ^ 2 / T := by
  rw [add_div' _ _ _ hT.ne', le_div_iff₀ hT]; nlinarith [sq_nonneg (w - T)]

theorem wm_mult_le (A B C : Finset ℕ) (V : ℕ → ℝ) (hV : ∀ ℓ, 0 ≤ V ℓ) {Y : ℝ}
    (hABC : ∀ q ∈ A, ∀ e ∈ B, ∀ f ∈ C, 1 ≤ q * (e * f) ∧ ((q * (e * f) : ℕ) : ℝ) ≤ Y)
    {T : ℝ} (hT : 0 < T) :
    ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, V (q * (e * f)) ≤
      T * ∑ ℓ ∈ Icc 1 ⌊Y⌋₊, V ℓ + (1 / T) * ∑ ℓ ∈ Icc 1 ⌊Y⌋₊, (ℓ.divisors.card : ℝ) ^ 6 * V ℓ := by
  set I := Icc 1 ⌊Y⌋₊
  have h1 : ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, V (q * (e * f)) =
      ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, ∑ ℓ ∈ I, (if q * (e * f) = ℓ then V ℓ else 0) := by
    refine sum_congr rfl fun q hq => sum_congr rfl fun e he => sum_congr rfl fun f hf => ?_
    rw [sum_ite_eq]
    have hm : q * (e * f) ∈ I := by
      obtain ⟨a1, a2⟩ := hABC q hq e he f hf
      exact mem_Icc.mpr ⟨a1, Nat.le_floor a2⟩
    rw [if_pos hm]
  have h2 : ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, ∑ ℓ ∈ I, (if q * (e * f) = ℓ then V ℓ else 0) =
      ∑ ℓ ∈ I, V ℓ * ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, (if q * (e * f) = ℓ then (1 : ℝ) else 0) := by
    have : ∀ q e f ℓ, (if q * (e * f) = ℓ then V ℓ else 0) =
        V ℓ * (if q * (e * f) = ℓ then (1 : ℝ) else 0) := by
      intro q e f ℓ; split_ifs <;> ring
    simp_rw [this, mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_comm]
  rw [h1, h2, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ℓ hℓ => ?_
  have hℓ1 : 1 ≤ ℓ := (mem_Icc.mp hℓ).1
  set w := ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, (if q * (e * f) = ℓ then (1 : ℝ) else 0)
  have hw0 : 0 ≤ w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs <;> norm_num
  have hw := wm_mult_count_le A B C hℓ1
  have hwT := wm_le_T_add hw0 hT
  have hw2 : w ^ 2 ≤ (ℓ.divisors.card : ℝ) ^ 6 := by
    have : (ℓ.divisors.card : ℝ) ^ 6 = ((ℓ.divisors.card : ℝ) ^ 3) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ hw0 hw 2
  have hVl := hV ℓ
  calc V ℓ * w ≤ V ℓ * (T + w ^ 2 / T) := mul_le_mul_of_nonneg_left hwT hVl
    _ ≤ V ℓ * (T + (ℓ.divisors.card : ℝ) ^ 6 / T) := by gcongr
    _ = _ := by ring

theorem wm_V_le_sq (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) {N : ℝ} (hN : 1 ≤ N) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓN : (ℓ : ℝ) ≤ N) : wmV α N ℓ ≤ 6 * N ^ 2 / ℓ := by
  have h := wm_V_le α hα (by linarith) (show 0 < ℓ by omega)
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  refine h.trans ?_
  rw [le_div_iff₀ hℓ']
  have e : (N + 1) * (1 + 2 * N / ℓ) * ℓ = (N + 1) * (ℓ + 2 * N) := by field_simp
  rw [e]; nlinarith

theorem wm_main_le (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) {N : ℝ} (hN : 1 ≤ N)
    (A B C : Finset ℕ) {Y : ℝ} (hY : 1 ≤ Y) (hYN : Y ≤ N)
    (hABC : ∀ q ∈ A, ∀ e ∈ B, ∀ f ∈ C, 1 ≤ q * (e * f) ∧ ((q * (e * f) : ℕ) : ℝ) ≤ Y)
    {T : ℝ} (hT : 0 < T) {Bd : ℝ} (hB : ∑ ℓ ∈ Icc 1 ⌊Y⌋₊, wmV α N ℓ ≤ Bd) :
    ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, wmV α N (q * (e * f)) ≤
      T * Bd + (1 / T) * (6 * N ^ 2 * (1 + Real.log Y) ^ (2 ^ 6)) := by
  refine (wm_mult_le A B C (wmV α N) (wm_V_nonneg α N) hABC hT).trans ?_
  have h2 : ∑ ℓ ∈ Icc 1 ⌊Y⌋₊, (ℓ.divisors.card : ℝ) ^ 6 * wmV α N ℓ ≤
      6 * N ^ 2 * (1 + Real.log Y) ^ (2 ^ 6) := by
    calc _ ≤ ∑ ℓ ∈ Icc 1 ⌊Y⌋₊, 6 * N ^ 2 * ((ℓ.divisors.card : ℝ) ^ 6 / ℓ) := by
          refine sum_le_sum fun ℓ hℓ => ?_
          have hℓ1 := (mem_Icc.mp hℓ).1
          have hℓY : (ℓ : ℝ) ≤ Y := (Nat.cast_le.mpr (mem_Icc.mp hℓ).2).trans (Nat.floor_le
            (by linarith))
          have := wm_V_le_sq α hα hN hℓ1 (hℓY.trans hYN)
          have h0 : (0 : ℝ) ≤ (ℓ.divisors.card : ℝ) ^ 6 := by positivity
          calc (ℓ.divisors.card : ℝ) ^ 6 * wmV α N ℓ ≤ (ℓ.divisors.card : ℝ) ^ 6 *
              (6 * N ^ 2 / ℓ) := mul_le_mul_of_nonneg_left this h0
            _ = _ := by ring
      _ = 6 * N ^ 2 * ∑ ℓ ∈ Icc 1 ⌊Y⌋₊, (ℓ.divisors.card : ℝ) ^ 6 / ℓ := by rw [mul_sum]
      _ ≤ _ := by
          gcongr
          exact DivMoment.sum_card_divisors_pow_div_le 6 hY
  have := mul_le_mul_of_nonneg_left hB hT.le
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / T by positivity)
  linarith

end

end Goldbach1745928.V7.Lichtman
