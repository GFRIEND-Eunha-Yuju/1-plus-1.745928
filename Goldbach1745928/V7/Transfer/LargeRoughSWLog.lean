import Goldbach1745928.V7.Transfer.LargeRoughSWDefs

/-!
# `lem:rough-sw`, coefficient `log n / log(2U)`: partial summation

On `n ∼ U`, `log n / log(2U) = ∑_{m < N} Δ_m 1_{m < n}` with `Δ_m ≥ 0`, `∑ Δ_m ≤ 1`
(`N = ⌊2U⌋`), so the sequence is a convex-type combination of the `a = 1` sequences on
`[max(lo, m+1), hi)`, and the discrepancy bound transfers.
-/

open Finset

namespace Goldbach1745928.V7.Transfer.RoughSW

open Goldbach1745928.V7.Lichtman

theorem rdisc_congr {α β : ℕ → ℝ} {U : ℝ} (h : ∀ n ∈ dyadic U, α n = β n) (d q c : ℕ) :
    rdisc α U d q c = rdisc β U d q c := by
  unfold rdisc
  rw [sum_congr rfl (fun n hn => h n (mem_filter.mp hn).1),
    sum_congr rfl (fun n hn => h n (mem_filter.mp hn).1)]

theorem rdisc_lincomb (s : Finset ℕ) (w : ℕ → ℝ) (α : ℕ → ℕ → ℝ) (U : ℝ) (d q c : ℕ) :
    rdisc (fun n => ∑ m ∈ s, w m * α m n) U d q c = ∑ m ∈ s, w m * rdisc (α m) U d q c := by
  unfold rdisc
  rw [sum_comm, sum_comm (s := {n ∈ dyadic U | n.Coprime (d * q)}), mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl (fun m _ => ?_)
  rw [mul_sub, mul_sum, mul_sum, mul_sum, mul_sum]
  congr 1
  all_goals try exact sum_congr rfl (fun _ _ => by ring)

theorem log_nat_mono (m : ℕ) : Real.log m ≤ Real.log (m + 1 : ℕ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast Nat.le_succ m)

open Classical in
theorem rseq_log_eq {z U : ℝ} (lo hi : ℕ) {n : ℕ} (hn : n ∈ dyadic U) :
    rseq z lo hi (fun n => Real.log n / Real.log (2 * U)) n =
      ∑ m ∈ range ⌊2 * U⌋₊, (Real.log (m + 1 : ℕ) / Real.log (2 * U) -
        Real.log m / Real.log (2 * U)) * rseq z (max lo (m + 1)) hi (fun _ => 1) n := by
  unfold dyadic at hn
  rw [mem_Ioc] at hn
  unfold rseq
  by_cases h : lo ≤ n ∧ n < hi ∧ AllPrimeFactorsGt z n
  · rw [if_pos h]
    have e : ∀ m ∈ range ⌊2 * U⌋₊, (Real.log (m + 1 : ℕ) / Real.log (2 * U) -
        Real.log m / Real.log (2 * U)) *
          (if max lo (m + 1) ≤ n ∧ n < hi ∧ AllPrimeFactorsGt z n then (1 : ℝ) else 0) =
        if m < n then (Real.log (m + 1 : ℕ) / Real.log (2 * U) -
          Real.log m / Real.log (2 * U)) else 0 := by
      intro m _
      by_cases hm : m < n
      · rw [if_pos ⟨max_le h.1 hm, h.2⟩, if_pos hm, mul_one]
      · rw [if_neg (fun h' => hm (by have := le_trans (le_max_right _ _) h'.1; omega)),
          if_neg hm, mul_zero]
    rw [sum_congr rfl e, ← sum_filter]
    have hf : {m ∈ range ⌊2 * U⌋₊ | m < n} = range n := by
      ext m; simp only [mem_filter, mem_range]; omega
    rw [hf, sum_range_sub (fun m : ℕ => Real.log m / Real.log (2 * U))]
    simp
  · rw [if_neg h]
    symm
    refine sum_eq_zero (fun m _ => ?_)
    rw [if_neg (fun h' => h ⟨le_trans (le_max_left _ _) h'.1, h'.2⟩), mul_zero]

theorem log_case {z U : ℝ} (hU : 1 / 2 < U) (lo hi d q c : ℕ) {Bd : ℝ}
    (hB : ∀ lo' : ℕ, |rdisc (rseq z lo' hi (fun _ => 1)) U d q c| ≤ Bd) :
    |rdisc (rseq z lo hi (fun n => Real.log n / Real.log (2 * U))) U d q c| ≤ Bd := by
  have hl : 0 < Real.log (2 * U) := Real.log_pos (by linarith)
  have hB0 : 0 ≤ Bd := (abs_nonneg _).trans (hB 0)
  rw [rdisc_congr (fun n hn => rseq_log_eq lo hi hn), rdisc_lincomb]
  set N := ⌊2 * U⌋₊
  have hΔ : ∀ m : ℕ, 0 ≤ Real.log (m + 1 : ℕ) / Real.log (2 * U) -
      Real.log m / Real.log (2 * U) := by
    intro m
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_right (log_nat_mono m) hl.le
  have hsum : ∑ m ∈ range N, (Real.log (m + 1 : ℕ) / Real.log (2 * U) -
      Real.log m / Real.log (2 * U)) ≤ 1 := by
    rw [sum_range_sub (fun m : ℕ => Real.log m / Real.log (2 * U))]
    simp only [Nat.cast_zero, Real.log_zero, zero_div, sub_zero]
    rw [div_le_one hl]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp; exact hl.le
    · exact Real.log_le_log (by exact_mod_cast hpos) (Nat.floor_le (by linarith))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ range N, |(Real.log (m + 1 : ℕ) / Real.log (2 * U) -
          Real.log m / Real.log (2 * U)) *
          rdisc (rseq z (max lo (m + 1)) hi (fun _ => 1)) U d q c|
      ≤ ∑ m ∈ range N, (Real.log (m + 1 : ℕ) / Real.log (2 * U) -
          Real.log m / Real.log (2 * U)) * Bd := by
        refine sum_le_sum (fun m _ => ?_)
        rw [abs_mul, abs_of_nonneg (hΔ m)]
        exact mul_le_mul_of_nonneg_left (hB _) (hΔ m)
    _ = (∑ m ∈ range N, (Real.log (m + 1 : ℕ) / Real.log (2 * U) -
          Real.log m / Real.log (2 * U))) * Bd := (sum_mul _ _ _).symm
    _ ≤ 1 * Bd := mul_le_mul_of_nonneg_right hsum hB0
    _ = Bd := one_mul _

end Goldbach1745928.V7.Transfer.RoughSW
