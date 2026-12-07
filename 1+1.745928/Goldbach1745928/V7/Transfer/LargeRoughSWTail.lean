import Goldbach1745928.V7.Transfer.LargeRoughSWRankin
import Goldbach1745928.V7.Transfer.LargeRoughSWAsym
import Goldbach1745928.V7.Transfer.LargeRoughSWExpand
import Goldbach1745928.V7.Transfer.LargeRoughSWDefs

/-!
# `lem:rough-sw` helpers: splitting the `b`-sum at `Y = U^{1/2}` and the Rankin tail
-/

open Finset

namespace Goldbach1745928.V7.Transfer.RoughSW

open Goldbach1745928.V7.Lichtman

theorem split_bound {h : ℕ → ℝ} {T : Finset ℕ}
    (hh : ∀ b, |h b| ≤ if b.primeFactors ⊆ T then 1 else 0) (Y : ℝ) (R : ℕ) (E : ℕ → ℝ)
    (hE : ∀ b, 0 ≤ E b) :
    ∑ b ∈ Icc 1 R, |h b| * (if ((b : ℕ) : ℝ) ≤ Y then E b else 2 * R / b) ≤
      ∑ b ∈ Icc 1 R with ((b : ℕ) : ℝ) ≤ Y, E b +
        2 * R * ∑ b ∈ Icc 1 R with b.primeFactors ⊆ T ∧ Y < ((b : ℕ) : ℝ), (1 / (b : ℝ)) := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 R) (fun b : ℕ => (b : ℝ) ≤ Y)]
  refine add_le_add ?_ ?_
  · refine sum_le_sum (fun b hb => ?_)
    rw [mem_filter] at hb
    rw [if_pos hb.2]
    have h1 : |h b| ≤ 1 := (hh b).trans (by split_ifs <;> norm_num)
    have := mul_le_mul_of_nonneg_right h1 (hE b)
    linarith
  · rw [mul_sum]
    have e : {b ∈ Icc 1 R | b.primeFactors ⊆ T ∧ Y < ((b : ℕ) : ℝ)} =
        {b ∈ {b ∈ Icc 1 R | ¬ ((b : ℕ) : ℝ) ≤ Y} | b.primeFactors ⊆ T} := by
      rw [filter_filter]
      refine filter_congr (fun b _ => ?_)
      rw [not_le]; tauto
    rw [e, sum_filter (s := {b ∈ Icc 1 R | ¬ ((b : ℕ) : ℝ) ≤ Y})]
    refine sum_le_sum (fun b hb => ?_)
    rw [mem_filter] at hb
    rw [if_neg hb.2]
    have hR : (0 : ℝ) ≤ 2 * R / b := by positivity
    have := mul_le_mul_of_nonneg_right (hh b) hR
    split_ifs at this ⊢ with hs
    · rw [mul_one_div]; linarith
    · rw [zero_mul] at this; exact this

theorem tail_total {δ c A x U : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hA : 0 < A)
    (hMert : ∀ z : ℝ, 3 ≤ z →
      ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 + 24 / (p : ℝ)) ≤ (Real.log z / c) ^ 24)
    (hx1 : 1 ≤ Real.log (Real.log x)) (hx2 : 2 * Real.log (Real.log x) ^ 3 ≤ Real.log x)
    (hx : 1 ≤ x) (hU0 : 0 < U) (hU1 : 1 ≤ Real.log U) (hUx : U ≤ x)
    (hxU : x ^ (3 * δ) ≤ U) {d D : ℕ} (hd : d ≠ 0)
    (hD : D.primeFactors ⊆ Nat.primesBelow (⌊z0 x⌋₊ + 1) ∪ d.primeFactors) (R : ℕ)
    (hR : (R : ℝ) ≤ 2 * U) :
    2 * R * ∑ b ∈ Icc 1 R with b.primeFactors ⊆ D.primeFactors ∧
        U ^ (1 / 2 : ℝ) < ((b : ℕ) : ℝ), (1 / (b : ℝ)) ≤
      tailK δ c A * U * (d.divisors.card : ℝ) ^ 3 / Real.log U ^ A := by
  obtain ⟨hz2, hz3, -⟩ := z0_facts hx1 hx2 hx
  set z := z0 x
  set η := 1 / Real.log z
  have hlz : 0 < Real.log z := by linarith
  have hη0 : 0 ≤ η := by positivity
  have hη2 : η ≤ 1 / 2 := by
    simp only [η]; rw [div_le_div_iff₀ hlz (by norm_num)]; linarith
  have hηz : η * Real.log z ≤ 1 := by simp only [η]; rw [div_mul_cancel₀ _ hlz.ne']
  have hY : 0 < U ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hU0 _
  have ht := rankin_tail hη0 hη2 (by linarith) hηz hY hD R
  have hP := hMert z hz3
  have h7 := seven_pow_le_card_divisors hd
  have hYη : ((U ^ (1 / 2 : ℝ)) ^ η)⁻¹ =
      Real.exp (-(1 / 2 * Real.log U / Real.log z)) := by
    rw [Real.rpow_def_of_pos hY, Real.log_rpow hU0, ← Real.exp_neg]
    congr 1; simp only [η]; ring
  have hnum := tail_numeric hδ hc hA hx1 hU0 hU1 hUx hxU
  have hS0 : 0 ≤ ∑ b ∈ Icc 1 R with b.primeFactors ⊆ D.primeFactors ∧
        U ^ (1 / 2 : ℝ) < ((b : ℕ) : ℝ), (1 / (b : ℝ)) := sum_nonneg (fun b _ => by positivity)
  have hτ : 0 ≤ (d.divisors.card : ℝ) ^ 3 := by positivity
  calc 2 * R * _ ≤ 4 * U * (((U ^ (1 / 2 : ℝ)) ^ η)⁻¹ *
        ((Real.log z / c) ^ 24 * (d.divisors.card : ℝ) ^ 3)) := by
        refine mul_le_mul (by linarith) (ht.trans ?_) hS0 (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hP h7 (by positivity) (by positivity)
    _ = (4 * U * Real.exp (-(1 / 2 * Real.log U / Real.log z)) * (Real.log z / c) ^ 24) *
        (d.divisors.card : ℝ) ^ 3 := by rw [hYη]; ring
    _ ≤ (tailK δ c A * U / Real.log U ^ A) * (d.divisors.card : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hnum hτ
    _ = _ := by ring

end Goldbach1745928.V7.Transfer.RoughSW
