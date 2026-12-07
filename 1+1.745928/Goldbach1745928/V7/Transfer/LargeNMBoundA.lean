import Goldbach1745928.V7.Transfer.LargeNMEngine
import Goldbach1745928.V7.Transfer.LargeNMRough
import Goldbach1745928.V7.Transfer.LargeNMNum

/-!
# V7 `lem:no-medium-slot`: numerics closing the rank-one and rank-two long-factor cases
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem exceptionalExponent_mono {r r' : ℕ} (h : r ≤ r') :
    ExceptionalValues.exceptionalExponent r 1 ≤ ExceptionalValues.exceptionalExponent r' 1 := by
  unfold ExceptionalValues.exceptionalExponent
  have h2 : r ^ 2 ≤ r' ^ 2 := Nat.pow_le_pow_left h 2
  have h4 : (r ^ 2) ^ 2 ≤ (r' ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
  omega

/-- Scale bounds for the coefficient sums and divisor weights. -/
theorem nm_scale_le {X : ℝ} {N : ℕ} (hX : 1 ≤ X) (hXN : X ≤ N) {l : ℕ} (hl : l ≤ 12) :
    (X * (1 + Real.log X)) ^ l ≤ (X * (1 + Real.log X)) ^ 12 ∧
      (1 + Real.log X) ^ l ≤ (1 + Real.log (2 * N)) ^ 12 := by
  have hL := Real.log_nonneg hX
  have hX0 : 0 < X := by linarith
  have h2N : X ≤ 2 * N := by linarith
  have hlog : Real.log X ≤ Real.log (2 * N) := Real.log_le_log hX0 h2N
  refine ⟨pow_le_pow_right₀ (by nlinarith) hl, ?_⟩
  calc (1 + Real.log X) ^ l ≤ (1 + Real.log (2 * N)) ^ l := by gcongr
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hl

/-- A box sum of divisor weights is dominated by the sum over `[1, n]²`. -/
theorem box_sum_le {v A₁ B₁ A₂ B₂ : ℕ} (n : ℕ) (hv : 1 ≤ v) (h₁ : 1 ≤ A₁) (h₂ : 1 ≤ A₂) :
    ∑ x ∈ Ico A₁ B₁, ∑ y ∈ Ico A₂ B₂,
        (if v * x * y = n then (x.divisors.card : ℝ) * y.divisors.card else 0) ≤
      ∑ x ∈ Ico 1 (n + 1), ∑ y ∈ Ico 1 (n + 1),
        (if v * x * y = n then (x.divisors.card : ℝ) * y.divisors.card else 0) := by
  have hnn : ∀ x y : ℕ, (0 : ℝ) ≤
      (if v * x * y = n then (x.divisors.card : ℝ) * y.divisors.card else 0) := by
    intro x y; split_ifs <;> positivity
  have hred : ∀ (A B : ℕ), 1 ≤ A → ∀ g : ℕ → ℝ, (∀ y, 0 ≤ g y) → (∀ y, n < y → g y = 0) →
      ∑ y ∈ Ico A B, g y ≤ ∑ y ∈ Ico 1 (n + 1), g y := by
    intro A B hA g hg0 hgn
    rw [← Finset.sum_filter_of_ne (p := fun y => y ≤ n) (fun y _ hne => by
      by_contra hc; exact hne (hgn y (by omega)))]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun y hy => by simp only [Finset.mem_filter, Finset.mem_Ico] at hy ⊢; omega)
      (fun _ _ _ => hg0 _)
  calc _ ≤ ∑ x ∈ Ico A₁ B₁, ∑ y ∈ Ico 1 (n + 1),
        (if v * x * y = n then (x.divisors.card : ℝ) * y.divisors.card else 0) := by
        refine Finset.sum_le_sum fun x hx => hred A₂ B₂ h₂ _ (hnn x) fun y hy => ?_
        have hx1 : 1 ≤ x := le_trans h₁ (Finset.mem_Ico.1 hx).1
        have := Nat.le_mul_of_pos_left y (show 0 < v * x by positivity)
        rw [if_neg (by omega)]
    _ ≤ _ := by
        refine hred A₁ B₁ h₁ _ (fun x => Finset.sum_nonneg fun y _ => hnn x y) fun x hx => ?_
        refine Finset.sum_eq_zero fun y hy => ?_
        have hy1 : 1 ≤ y := (Finset.mem_Ico.1 hy).1
        have h1 := Nat.le_mul_of_pos_left x (show 0 < v by omega)
        have h2 := Nat.le_mul_of_pos_right (v * x) (show 0 < y by omega)
        rw [if_neg (by omega)]

theorem nm_finish (A : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (C Cc : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 16 ≤ N ∧ 1 ≤ 2 * (N : ℝ) ^ (3 * δ) ∧ 2 * (N : ℝ) ^ (3 * δ) ≤ N ∧
      ∀ Q : ℕ, (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → 0 ≤ Cc → ∀ (S D : ℝ) (r : ℕ), 0 ≤ S →
      S ≤ (2 * (N : ℝ) ^ (3 * δ) * (1 + Real.log (2 * (N : ℝ) ^ (3 * δ)))) ^ 12 → 0 ≤ D →
      D ≤ (1 + Real.log (2 * N)) ^ 12 → r ≤ 16 →
      S * (yNM N ^ 2 * (C * Cc * (Q : ℝ) ^ (3 / 2 + 1 / 100 : ℝ) * (1 + Real.log (2 * N)) ^ 2)) +
          Cc * (2 * (1 + Real.log (2 * N)) ^ 2 * D) * Real.sqrt (((excSet N).card : ℝ) *
            (12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent r 1)) ≤
        (N : ℝ) / Real.log N ^ A := by
  set e := ExceptionalValues.exceptionalExponent 16 1
  obtain ⟨N₁, h₁⟩ := nm_num_main A hδ hδ1 (C * max Cc 0) 0
  obtain ⟨K, N₂, h₂⟩ := excSet_card (2 * |A| + 2 * (14 : ℕ) + e + 2) (by positivity)
  obtain ⟨N₃, h₃⟩ := nm_num_exc A K (2 * max Cc 0) 14 e
  obtain ⟨N₄, h₄⟩ := nm_num_class hδ hδ1
  refine ⟨max (max N₁ ⌈N₂⌉₊) (max N₃ N₄), fun N hN => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩ := hN
  obtain ⟨h16, -, -, -, -, hXN, -⟩ := h₄ N hN₄
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hX1 : 1 ≤ 2 * (N : ℝ) ^ (3 * δ) := by
    have := Real.one_le_rpow hN1 (by linarith : 0 ≤ 3 * δ); linarith
  refine ⟨h16, hX1, hXN, fun Q hQ hCc S D r hS0 hS hD0 hD hr => ?_⟩
  rw [max_eq_left hCc] at h₁ h₃
  set L := 1 + Real.log (2 * N) with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith); linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hpos : 0 ≤ (N : ℝ) / (4 * Real.log N ^ A) := by
    have := Real.rpow_pos_of_pos hlogN A; positivity
  -- main term
  set M := yNM N ^ 2 * (C * Cc * (Q : ℝ) ^ (3 / 2 + 1 / 100 : ℝ) * L ^ 2)
  have hM0 : 0 ≤ M := by
    have : 0 ≤ yNM N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have : 0 ≤ (Q : ℝ) ^ (3 / 2 + 1 / 100 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  have hmain : S * M ≤ N / (4 * Real.log N ^ A) := by
    have := h₁ N hN₁ Q hQ
    rw [pow_zero, mul_one] at this
    exact (mul_le_mul_of_nonneg_right hS hM0).trans this
  -- exceptional term
  have hE0 : (0 : ℝ) ≤ (excSet N).card := Nat.cast_nonneg _
  have hEK := h₂ N (le_trans (Nat.le_ceil _) (by exact_mod_cast hN₂))
  have hexc := h₃ N hN₃ _ hE0 hEK
  have hsq : Real.sqrt (((excSet N).card : ℝ) * (12 * N * L ^ ExceptionalValues.exceptionalExponent r 1)) ≤
      Real.sqrt (((excSet N).card : ℝ) * (12 * N * L ^ e)) := by
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hE0
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_right₀ hL1 (exceptionalExponent_mono hr)
  have hsq0 := Real.sqrt_nonneg (((excSet N).card : ℝ) *
    (12 * N * L ^ ExceptionalValues.exceptionalExponent r 1))
  have hcoef : Cc * (2 * L ^ 2 * D) ≤ 2 * Cc * L ^ 14 := by
    have : L ^ 14 = L ^ 2 * L ^ 12 := by rw [← pow_add]
    rw [this]
    have : 0 ≤ L ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hD this
    nlinarith
  have hexc' : Cc * (2 * L ^ 2 * D) * Real.sqrt (((excSet N).card : ℝ) *
      (12 * N * L ^ ExceptionalValues.exceptionalExponent r 1)) ≤ N / (4 * Real.log N ^ A) := by
    refine le_trans ?_ hexc
    calc _ ≤ 2 * Cc * L ^ 14 * Real.sqrt (((excSet N).card : ℝ) *
          (12 * N * L ^ ExceptionalValues.exceptionalExponent r 1)) :=
          mul_le_mul_of_nonneg_right hcoef hsq0
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  have : (N : ℝ) / (4 * Real.log N ^ A) + N / (4 * Real.log N ^ A) ≤ N / Real.log N ^ A := by
    have hA := Real.rpow_pos_of_pos hlogN A
    rw [← add_div, div_le_div_iff₀ (by positivity) hA]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  linarith

end Goldbach1745928.V7.Transfer
