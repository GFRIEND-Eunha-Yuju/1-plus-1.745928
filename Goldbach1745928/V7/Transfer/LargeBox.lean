import Goldbach1745928.V7.Transfer.LargeBasic

/-! # `trueDisc` of a rank-one or rank-two box as `wErr` of slot products -/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

theorem sum_range_eq_Icc {N : ℕ} (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ n ∈ range N, f n = ∑ n ∈ Icc 1 (N - 1), f n := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : range N = insert 0 (Icc 1 (N - 1)) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [this, Finset.sum_insert (by simp), h0, zero_add]

theorem slotAF_mem {lo hi n : ℕ} (h : slotAF lo hi n ≠ 0) :
    n ∈ (Ico lo hi).filter Nat.Prime := by
  rw [slotAF_apply] at h
  split_ifs at h with hc
  · simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩
  · exact absurd rfl h

theorem slotAF_of_mem {lo hi n : ℕ} (h : n ∈ (Ico lo hi).filter Nat.Prime) :
    slotAF lo hi n = 1 := by
  simp only [Finset.mem_filter, Finset.mem_Ico] at h
  rw [slotAF_apply, if_pos ⟨h.1.1, h.1.2, h.2⟩]

theorem trueDisc_eq_wErr_one {N Q : ℕ} (b : Box 1) (c : ℕ → ℝ)
    (hlt : ∀ p ∈ b.tuples, ∏ j, p j < N) :
    trueDisc N Q b c = wErr N Q c (slotAF (b.lo 0) (b.hi 0)) := by
  unfold trueDisc wErr
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [boxTerm_eq b hlt d, Box.sum_tuples_one]
  congr 1
  have hsub : b.primes1 ⊆ range N := by
    intro q hq
    have hmem : (fun _ : Fin 1 => q) ∈ b.tuples := by
      simp only [Box.tuples, Fintype.mem_piFinset]
      intro i; rw [Subsingleton.elim i 0]; simpa [Box.primes1] using hq
    have := hlt _ hmem
    simpa using this
  rw [← Finset.sum_subset hsub (fun n _ hn => by
    have : slotAF (b.lo 0) (b.hi 0) n = 0 := by
      by_contra h; exact hn (by simpa [Box.primes1] using slotAF_mem h)
    rw [this, zero_mul])]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [slotAF_of_mem (by simpa [Box.primes1] using hq), one_mul]

theorem trueDisc_eq_wErr_two {N Q : ℕ} (b : Box 2) (c : ℕ → ℝ)
    (hlt : ∀ p ∈ b.tuples, ∏ j, p j < N) :
    trueDisc N Q b c =
      wErr N Q c (slotAF (b.lo 0) (b.hi 0) * slotAF (b.lo 1) (b.hi 1)) := by
  set S0 := (Ico (b.lo 0) (b.hi 0)).filter Nat.Prime
  set S1 := (Ico (b.lo 1) (b.hi 1)).filter Nat.Prime
  have hpair : ∀ x ∈ S0, ∀ y ∈ S1, ![x, y] ∈ b.tuples := by
    intro x hx y hy
    simp only [Box.tuples, Fintype.mem_piFinset]
    intro i; fin_cases i
    · simpa [S0, and_assoc] using hx
    · simpa [S1, and_assoc] using hy
  have htup : ∀ g : ℕ → ℝ, ∑ p ∈ b.tuples, g (∏ j, p j) = ∑ x ∈ S0, ∑ y ∈ S1, g (x * y) := by
    intro g
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p => (p 0, p 1)) (fun q => ![q.1, q.2]) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Box.tuples, Fintype.mem_piFinset] at hp
      simp only [Finset.mem_product]
      exact ⟨hp 0, hp 1⟩
    · intro q hq
      simp only [Finset.mem_product] at hq
      exact hpair _ hq.1 _ hq.2
    · intro p _; funext i; fin_cases i <;> rfl
    · intro q _; rfl
    · intro p _; simp [Fin.prod_univ_two]
  unfold trueDisc wErr
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [boxTerm_eq b hlt d, htup]
  congr 1
  rw [sum_range_eq_Icc _ (by simp)]
  rw [sum_mul_apply _ _ (S := S0) (T := S1) (fun x hx => slotAF_mem hx)
    (fun y hy => slotAF_mem hy) (fun x hx y hy => by
      have := hlt _ (hpair x hx y hy)
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      have hx1 : 1 ≤ x := (Finset.mem_filter.mp hx).2.one_lt.le
      have hy1 : 1 ≤ y := (Finset.mem_filter.mp hy).2.one_lt.le
      exact ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by omega⟩)]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [slotAF_of_mem hx, slotAF_of_mem hy]; ring

end Goldbach1745928.V7.Transfer
