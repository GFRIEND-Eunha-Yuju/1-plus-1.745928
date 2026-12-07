import Goldbach1745928.V7.Transfer.LargeNMDefs

/-!
# V7 `lem:no-medium-slot`: one cut slot as a sum over boxes
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

/-- The box `[max(2^r/2+1, ⌈lo/s⌉), min(2^r+1, ⌈t/s⌉))` cuts out `x ∈ dy r`, `lo ≤ s x < t`. -/
theorem mem_box_iff {s : ℕ} (hs : 1 ≤ s) (r lo t x : ℕ) :
    x ∈ Ico (max (2 ^ r / 2 + 1) ((lo + s - 1) / s)) (min (2 ^ r + 1) ((t + s - 1) / s)) ↔
      x ∈ dy r ∧ lo ≤ s * x ∧ s * x < t := by
  have h1 : (lo + s - 1) / s ≤ x ↔ lo ≤ s * x := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  have h2 : (t + s - 1) / s ≤ x ↔ t ≤ s * x := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  rw [dy_eq, Finset.mem_Ico, Finset.mem_Ioc, max_le_iff, lt_min_iff, h1]
  have h3 : x < (t + s - 1) / s ↔ s * x < t := by rw [← not_le, h2, not_le]
  rw [h3]
  omega

/-- One cut slot with a non-Möbius long factor, expanded over the boxes. -/
theorem slot_expand (a : ArithmeticFunction ℝ) (z : ℝ) (Y : ℕ) (k : SlotKind) (r lo t N : ℕ)
    (hk : k ≠ .mob) (ht : t ≤ N) {n : ℕ} (hn : n ≠ 0) :
    cutAF lo t (a * facAF z Y (k, r)) n =
      ∑ s ∈ Ico 1 N, a s * ∑ x ∈ Ico (max (2 ^ r / 2 + 1) ((lo + s - 1) / s))
        (min (2 ^ r + 1) ((t + s - 1) / s)),
          if s * x = n then k.raw x * roughInd z x else 0 := by
  have hin : ∀ s ∈ Ico 1 N, (∑ x ∈ Ico (max (2 ^ r / 2 + 1) ((lo + s - 1) / s))
        (min (2 ^ r + 1) ((t + s - 1) / s)),
          if s * x = n then k.raw x * roughInd z x else 0) =
        ∑ x ∈ range (n + 1), if s * x = n then
          (if x ∈ dy r ∧ (lo ≤ n ∧ n < t) then k.raw x * roughInd z x else 0) else 0 := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Ico.1 hs).1
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, mem_box_iff hs1, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      subst h4
      exact ⟨⟨by nlinarith, rfl⟩, h1, h2, h3⟩
    · rintro ⟨⟨_, h4⟩, h1, h2, h3⟩
      subst h4
      exact ⟨⟨h1, h2, h3⟩, rfl⟩
  rw [Finset.sum_congr rfl (fun s hs => by rw [hin s hs])]
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [← Finset.sum_product' (s := Ico 1 N) (t := range (n + 1))
    (f := fun s x => if s * x = n then
      (if x ∈ dy r ∧ (lo ≤ n ∧ n < t) then a s * (k.raw x * roughInd z x) else 0) else 0)]
  rw [← Finset.sum_filter, cutAF_apply, mul_apply]
  by_cases hc : lo ≤ n ∧ n < t
  · rw [if_pos hc]
    have hset : (Ico 1 N ×ˢ range (n + 1)).filter (fun p => p.1 * p.2 = n) =
        n.divisorsAntidiagonal := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range,
        Nat.mem_divisorsAntidiagonal]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, hn⟩
      · rintro ⟨h, -⟩
        have h1 : p.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at h; exact hn h.symm
        have h2 : p.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at h; exact hn h.symm
        refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, h⟩
        · have : p.1 ≤ n := h ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
          omega
        · have : p.2 ≤ n := h ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
          omega
    rw [hset]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [facAF_apply]
    simp only [hk, false_imp_iff, and_true, hc, roughInd]
    split_ifs <;> simp_all
  · rw [if_neg hc]
    symm
    exact Finset.sum_eq_zero fun p _ => by simp [hc]

end Goldbach1745928.V7.Transfer
