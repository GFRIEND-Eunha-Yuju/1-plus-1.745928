import Goldbach1745928.V7.Transfer.LargeNMDefs

/-!
# V7 `lem:no-medium-slot`: helper lemmas for the cell decomposition (generic)

* `mul3_apply_box`: a triple Dirichlet product as a box sum.
* `cell_mem`: membership in a cell of `[2^r/2+1, 2^r+1)`.
* `sum_cells_eq`, `sum_cells_le`: summing over the cells.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

theorem cells_mul_apply (f g : ArithmeticFunction ℝ) {S T : Finset ℕ} {n : ℕ}
    (hST : ∀ x y, x * y = n → f x ≠ 0 → g y ≠ 0 → x ∈ S ∧ y ∈ T) (hn : n ≠ 0) :
    (f * g) n = ∑ x ∈ S, ∑ y ∈ T, if x * y = n then f x * g y else 0 := by
  rw [ArithmeticFunction.mul_apply, ← Finset.sum_product' (f := fun x y =>
    if x * y = n then f x * g y else 0), ← Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun p hp => ?_) (fun p hp hp' => ?_)
  · obtain ⟨_, h⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨h, hn⟩
  · obtain ⟨h, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    by_cases h1 : f p.1 = 0
    · rw [h1, zero_mul]
    · by_cases h2 : g p.2 = 0
      · rw [h2, mul_zero]
      · obtain ⟨hs, ht⟩ := hST _ _ h h1 h2
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, h⟩) hp'

theorem mul3_apply_box (f g h : ArithmeticFunction ℝ) {N n : ℕ} {X Y : Finset ℕ}
    (hg : ∀ x, g x ≠ 0 → x ∈ X) (hh : ∀ y, h y ≠ 0 → y ∈ Y) (hn : n ≠ 0) (hnN : n < N) :
    (f * g * h) n = ∑ s ∈ Ico 1 N, ∑ x ∈ X, ∑ y ∈ Y,
      if s * x * y = n then f s * (g x * h y) else 0 := by
  have hdiv : ∀ x y, x * y = n → x ∈ Ico 1 N ∧ y ∈ Ico 1 N := by
    intro x y hxy
    have hx : x ≠ 0 := by rintro rfl; simp at hxy; omega
    have hy : y ≠ 0 := by rintro rfl; simp at hxy; omega
    have h1 : x ≤ n := hxy ▸ Nat.le_mul_of_pos_right x (by omega)
    have h2 : y ≤ n := hxy ▸ Nat.le_mul_of_pos_left y (by omega)
    simp only [mem_Ico]; omega
  rw [mul_assoc, cells_mul_apply f (g * h) (S := Ico 1 N) (T := Ico 1 N)
    (fun x y hxy _ _ => hdiv x y hxy) hn]
  refine sum_congr rfl fun s hs => ?_
  have hs1 : 1 ≤ s := (mem_Ico.1 hs).1
  have hrep : ∀ m ∈ Ico 1 N, (g * h) m = ∑ x ∈ X, ∑ y ∈ Y,
      if x * y = m then g x * h y else 0 :=
    fun m hm => cells_mul_apply g h (fun x y _ hx hy => ⟨hg x hx, hh y hy⟩)
      (by have := (mem_Ico.1 hm).1; omega)
  have : ∀ m ∈ Ico 1 N, (if s * m = n then f s * (g * h) m else 0) =
      ∑ x ∈ X, ∑ y ∈ Y, if m = x * y then (if s * (x * y) = n then f s * (g x * h y) else 0)
        else 0 := by
    intro m hm
    rw [hrep m hm]
    split_ifs with hsm
    · rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases hxy : m = x * y
      · subst hxy; simp [hsm]
      · rw [if_neg (Ne.symm hxy), if_neg hxy, mul_zero]
    · symm
      refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
      by_cases hxy : m = x * y
      · subst hxy; simp [hsm]
      · rw [if_neg hxy]
  rw [sum_congr rfl this]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_ite_eq', ← mul_assoc]
  split_ifs with h1 h3 h3
  · rfl
  · rfl
  · exact absurd (hdiv s (x * y) (by rw [← mul_assoc]; exact h3)).2 h1
  · rfl

theorem cellG_mem {P P' H j x : ℕ} (hH : 1 ≤ H) :
    x ∈ Ico (P + j * H) (min (P + (j + 1) * H) P') ↔ x ∈ Ico P P' ∧ (x - P) / H = j := by
  simp only [mem_Ico, lt_min_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by nlinarith, h3⟩, le_antisymm ?_ ?_⟩
    · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
      rw [Nat.succ_mul]; rw [Nat.succ_mul] at h2; omega
    · rw [Nat.le_div_iff_mul_le (by omega)]; omega
  · rintro ⟨⟨h1, h3⟩, h2⟩
    have hl : j * H ≤ x - P := by rw [← h2]; exact Nat.div_mul_le_self _ _
    have hu : x - P < ((x - P) / H + 1) * H := by
      rw [← Nat.succ_eq_add_one, ← Nat.div_lt_iff_lt_mul (by omega)]; omega
    rw [h2, Nat.succ_mul] at hu
    rw [Nat.succ_mul]
    omega

theorem sum_cells_ite {P P' H J x : ℕ} (hH : 1 ≤ H) (φ : ℕ → ℝ) :
    ∑ j ∈ range J, (if x ∈ Ico (P + j * H) (min (P + (j + 1) * H) P') then φ j else 0) =
      if (x - P) / H < J ∧ x ∈ Ico P P' then φ ((x - P) / H) else 0 := by
  rw [sum_congr rfl fun j _ => show (if x ∈ Ico (P + j * H) (min (P + (j + 1) * H) P')
      then φ j else 0) = if (x - P) / H = j then (if x ∈ Ico P P' then φ j else 0) else 0 by
    simp only [cellG_mem hH]; split_ifs <;> simp_all, sum_ite_eq]
  simp only [mem_range]
  split_ifs <;> simp_all

theorem sum_cells_eq {P P' H J x : ℕ} (hH : 1 ≤ H) (hJ : P' ≤ P + J * H) (hx : x ∈ Ico P P')
    (φ : ℕ → ℝ) :
    ∑ j ∈ range J, (if x ∈ Ico (P + j * H) (min (P + (j + 1) * H) P') then φ j else 0) =
      φ ((x - P) / H) := by
  refine (sum_cells_ite hH φ).trans (if_pos ⟨?_, hx⟩)
  have := mem_Ico.1 hx
  exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)

theorem sum_cells_le {P P' H J : ℕ} (Φ : ℕ → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) :
    ∑ j ∈ range J, ∑ x ∈ Ico (P + j * H) (min (P + (j + 1) * H) P'), Φ x ≤
      ∑ x ∈ Ico P P', Φ x := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp only [mul_zero, add_zero]
    rw [sum_eq_zero fun j _ => by
      rw [Ico_eq_empty (by omega), sum_empty]]
    exact sum_nonneg fun x _ => hΦ x
  have hsub : ∀ j, Ico (P + j * H) (min (P + (j + 1) * H) P') ⊆ Ico P P' := fun j x hx =>
    ((cellG_mem hH).1 hx).1
  rw [sum_congr rfl fun j _ => by rw [← inter_eq_right.mpr (hsub j), ← sum_ite_mem], sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_cells_ite hH]
  split_ifs
  · exact le_rfl
  · exact hΦ x

end Goldbach1745928.V7.Transfer
