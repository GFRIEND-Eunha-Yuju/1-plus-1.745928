import Goldbach1745928.V7.Transfer.LargeDefs
import Goldbach1745928.ExceptionalValues

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wErr_eq_rows (N Q : ℕ) (c : ℕ → ℝ) (f : ArithmeticFunction ℝ) (E : Finset ℕ)
    (hE : ∀ n ∈ range N, f n ≠ 0 → n ∈ E) (hE' : E ⊆ range N) :
    wErr N Q c f = ∑ n ∈ E, f n * (ExceptionalValues.progressionRow (Icc 1 Q) c (N : ℤ) n -
      ExceptionalValues.coprimeRow (Icc 1 Q) c n) := by
  have h1 : ∀ d, ∑ n ∈ range N, f n * kern N d n = ∑ n ∈ E, f n * kern N d n := fun d =>
    (Finset.sum_subset hE' (fun n hn hnE => by
      have : f n = 0 := by by_contra h; exact hnE (hE n hn h)
      simp [this])).symm
  unfold wErr
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold ExceptionalValues.progressionRow ExceptionalValues.coprimeRow kern
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

theorem wErr_exceptional {N Q : ℕ} {c : ℕ → ℝ} {Cc D : ℝ} (r : ℕ) (hN : 1 ≤ N) (hQ : Q ≤ N)
    (hc : ∀ d, |c d| ≤ Cc) (f : ArithmeticFunction ℝ) (S : Finset ℕ)
    (hS : ∀ n ∈ range N, f n ≠ 0 → n ∈ S) (hf : ∀ n, |f n| ≤ D * (fouvryTau r n : ℝ)) :
    |wErr N Q c f| ≤ Cc * D * Real.sqrt ((S.card : ℝ) *
      (12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent r 1)) := by
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hc 0)
  have hD : 0 ≤ D := by
    have := (abs_nonneg _).trans (hf 1); simpa using this
  set E := (S ∩ range N).filter (· ≠ 0) with hEdef
  have hEsub : E ⊆ range N := fun n hn => (Finset.mem_inter.mp (Finset.mem_filter.mp hn).1).2
  have hEc : (E.card : ℝ) ≤ S.card := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_le_card Finset.inter_subset_left)
  have hrows := wErr_eq_rows N Q c f E (fun n hn hf0 => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hS n hn hf0, hn⟩, ?_⟩
    rintro rfl; exact hf0 (by simp)) hEsub
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set W : ℝ := 12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent r 1
  have hW : 0 ≤ W := by
    have : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    positivity
  rcases hCc.eq_or_lt with h0 | hpos
  · have : ∀ d, c d = 0 := fun d => abs_nonpos_iff.mp (h0 ▸ hc d)
    have hz : wErr N Q c f = 0 := by unfold wErr; simp [this]
    rw [hz, abs_zero]; positivity
  set c' : ℕ → ℝ := fun d => c d / Cc
  have hsq := ExceptionalValues.exceptional_signed_sq_le (r := r) (s := 1) (a := (N : ℤ))
    (x := (N : ℝ)) hNr (by simp) hD E (Icc 1 Q)
    (fun n hn => by
      have h1 := Finset.mem_range.mp (hEsub hn)
      have h2 := (Finset.mem_filter.mp hn).2
      rw [Finset.mem_Ioc, Nat.floor_natCast]; omega)
    (fun q hq => by
      rw [Finset.mem_Icc] at hq
      rw [Finset.mem_Ioc, Nat.floor_natCast]; omega)
    (fun n hn => by
      have := Finset.mem_range.mp (hEsub hn)
      exact_mod_cast this.ne)
    f c' (fun n _ => hf n)
    (fun q hq => by
      rw [Finset.mem_Icc] at hq
      rw [fouvryTau_order_one (by omega), Nat.cast_one, abs_div, abs_of_pos hpos]
      exact (div_le_one hpos).mpr (hc q))
  have hrow : ∀ n, ExceptionalValues.progressionRow (Icc 1 Q) c (N : ℤ) n -
      ExceptionalValues.coprimeRow (Icc 1 Q) c n =
      Cc * (ExceptionalValues.progressionRow (Icc 1 Q) c' (N : ℤ) n -
        ExceptionalValues.coprimeRow (Icc 1 Q) c' n) := by
    intro n
    unfold ExceptionalValues.progressionRow ExceptionalValues.coprimeRow
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun q _ => ?_
      simp only [c']; split_ifs <;> field_simp ; ring
    · refine Finset.sum_congr rfl fun q _ => ?_
      simp only [c']; split_ifs <;> field_simp ; ring
  set X := ∑ n ∈ E, f n * (ExceptionalValues.progressionRow (Icc 1 Q) c' (N : ℤ) n -
      ExceptionalValues.coprimeRow (Icc 1 Q) c' n)
  have hX : wErr N Q c f = Cc * X := by
    rw [hrows, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hrow]; ring
  have hXle : |X| ≤ D * Real.sqrt ((E.card : ℝ) * W) := by
    rw [← Real.sqrt_sq (abs_nonneg X), ← Real.sqrt_sq hD, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [← mul_assoc]; exact hsq)
  rw [hX, abs_mul, abs_of_pos hpos, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hXle.trans ?_) hCc
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hEc hW)) hD

end Goldbach1745928.V7.Transfer
