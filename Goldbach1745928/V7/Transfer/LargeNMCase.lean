import Goldbach1745928.V7.Transfer.LargeNMCaseA

/-!
# V7 `lem:no-medium-slot`: one long variable per slot as a rectangle combination
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

/-- Rank one, one long factor. -/
theorem case1_eq (a : ArithmeticFunction ℝ) (z : ℝ) (Y : ℕ) (k : SlotKind) (r lo t N : ℕ)
    (hk : k ≠ .mob) (ht : t ≤ N) :
    cutAF lo t (a * facAF z Y (k, r)) =
      engF (Ico 1 N) id (fun s => a s) (fun s => max (2 ^ r / 2 + 1) ((lo + s - 1) / s))
        (fun s => min (2 ^ r + 1) ((t + s - 1) / s)) (fun _ => 1) (fun _ => 2)
        k.raw SlotKind.one.raw (roughInd z) := by
  ext n
  rw [engF_apply]
  by_cases hn : n = 0
  · subst hn; simp
  rw [if_neg hn, slot_expand a z Y k r lo t N hk ht hn]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : roughInd z 1 = 1 := by simp [roughInd, HeathBrown.rough_one]
  simp [h1, SlotKind.raw]

/-- Rank two, one long factor in each slot. -/
theorem case3_eq (a₁ a₂ : ArithmeticFunction ℝ) (z : ℝ) (Y₁ Y₂ : ℕ) (k₁ k₂ : SlotKind)
    (r₁ r₂ lo₁ t₁ lo₂ t₂ N : ℕ) (hk₁ : k₁ ≠ .mob) (hk₂ : k₂ ≠ .mob) (ht₁ : t₁ ≤ N)
    (ht₂ : t₂ ≤ N) :
    cutAF lo₁ t₁ (a₁ * facAF z Y₁ (k₁, r₁)) * cutAF lo₂ t₂ (a₂ * facAF z Y₂ (k₂, r₂)) =
      engF (Ico 1 N ×ˢ Ico 1 N) (fun σ => σ.1 * σ.2) (fun σ => a₁ σ.1 * a₂ σ.2)
        (fun σ => max (2 ^ r₁ / 2 + 1) ((lo₁ + σ.1 - 1) / σ.1))
        (fun σ => min (2 ^ r₁ + 1) ((t₁ + σ.1 - 1) / σ.1))
        (fun σ => max (2 ^ r₂ / 2 + 1) ((lo₂ + σ.2 - 1) / σ.2))
        (fun σ => min (2 ^ r₂ + 1) ((t₂ + σ.2 - 1) / σ.2))
        k₁.raw k₂.raw (roughInd z) := by
  ext n
  rw [engF_apply]
  by_cases hn : n = 0
  · subst hn; simp
  rw [if_neg hn, mul_apply]
  have hne : ∀ q ∈ n.divisorsAntidiagonal, q.1 ≠ 0 ∧ q.2 ≠ 0 := by
    intro q hq
    rw [Nat.mem_divisorsAntidiagonal] at hq
    exact mul_ne_zero_iff.1 (hq.1 ▸ hn)
  rw [Finset.sum_congr rfl fun q hq => by
    rw [slot_expand a₁ z Y₁ k₁ r₁ lo₁ t₁ N hk₁ ht₁ (hne q hq).1,
      slot_expand a₂ z Y₂ k₂ r₂ lo₂ t₂ N hk₂ ht₂ (hne q hq).2]]
  have hprod : ∀ q : ℕ × ℕ,
      (∑ s₁ ∈ Ico 1 N, a₁ s₁ * ∑ x ∈ Ico (max (2 ^ r₁ / 2 + 1) ((lo₁ + s₁ - 1) / s₁))
        (min (2 ^ r₁ + 1) ((t₁ + s₁ - 1) / s₁)),
          if s₁ * x = q.1 then k₁.raw x * roughInd z x else 0) *
      (∑ s₂ ∈ Ico 1 N, a₂ s₂ * ∑ y ∈ Ico (max (2 ^ r₂ / 2 + 1) ((lo₂ + s₂ - 1) / s₂))
        (min (2 ^ r₂ + 1) ((t₂ + s₂ - 1) / s₂)),
          if s₂ * y = q.2 then k₂.raw y * roughInd z y else 0) =
      ∑ s₁ ∈ Ico 1 N, ∑ s₂ ∈ Ico 1 N,
        ∑ x ∈ Ico (max (2 ^ r₁ / 2 + 1) ((lo₁ + s₁ - 1) / s₁))
          (min (2 ^ r₁ + 1) ((t₁ + s₁ - 1) / s₁)),
        ∑ y ∈ Ico (max (2 ^ r₂ / 2 + 1) ((lo₂ + s₂ - 1) / s₂))
          (min (2 ^ r₂ + 1) ((t₂ + s₂ - 1) / s₂)),
          (a₁ s₁ * if s₁ * x = q.1 then k₁.raw x * roughInd z x else 0) *
          (a₂ s₂ * if s₂ * y = q.2 then k₂.raw y * roughInd z y else 0) := by
    intro q
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun q _ => hprod q, Finset.sum_product]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
  have hq : ∀ q : ℕ × ℕ, (a₁ s₁ * if s₁ * x = q.1 then k₁.raw x * roughInd z x else 0) *
      (a₂ s₂ * if s₂ * y = q.2 then k₂.raw y * roughInd z y else 0) =
      if (s₁ * x, s₂ * y) = q then
        a₁ s₁ * a₂ s₂ * (k₁.raw x * roughInd z x * (k₂.raw y * roughInd z y)) else 0 := by
    rintro ⟨q₁, q₂⟩
    simp only [Prod.mk.injEq]
    by_cases h1 : s₁ * x = q₁ <;> by_cases h2 : s₂ * y = q₂ <;>
      simp only [h1, h2, if_true, if_false, and_true, and_false,
        mul_zero, zero_mul]
    ring
  rw [Finset.sum_congr rfl fun q _ => hq q, Finset.sum_ite_eq]
  have he : s₁ * x * (s₂ * y) = s₁ * s₂ * x * y := by ring
  simp only [Nat.mem_divisorsAntidiagonal, he, hn, ne_eq, not_false_eq_true, and_true,
    mul_ite, mul_zero]

end Goldbach1745928.V7.Transfer
