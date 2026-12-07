import Goldbach1745928.V7.Transfer.LargeNMCellsA

/-!
# V7 `lem:no-medium-slot`: helper lemmas for the cell decomposition (specific)

* `facAF_of_ne_mob`, `cutAF_mul3_rep`: the box expansion of `(a * f₁) * f₂`.
* `cells_ceilDiv_le_iff`, `cells_lt_ceilDiv_iff`: ceiling-division bounds.
* `cells_arith_lo`, `cells_arith_hi`: the support arithmetic near `lo` and `t`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

theorem cells_ceilDiv_le_iff {A e : ℕ} (he : 1 ≤ e) (m : ℕ) :
    (A + e - 1) / e ≤ m ↔ A ≤ e * m := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, mul_comm e m]
  omega

theorem cells_lt_ceilDiv_iff {B e : ℕ} (he : 1 ≤ e) (m : ℕ) :
    m < (B + e - 1) / e ↔ e * m < B := by
  rw [← not_le, cells_ceilDiv_le_iff he, not_le]

theorem facAF_of_ne_mob (z : ℝ) (Y : ℕ) {k : SlotKind} (hk : k ≠ .mob) (r x : ℕ) :
    facAF z Y (k, r) x =
      if x ∈ Ico (2 ^ r / 2 + 1) (2 ^ r + 1) then k.raw x * roughInd z x else 0 := by
  rw [facAF_apply, dy_eq]
  have hiff : x ∈ Ioc (2 ^ r / 2) (2 ^ r) ↔ x ∈ Ico (2 ^ r / 2 + 1) (2 ^ r + 1) := by
    simp only [mem_Ioc, mem_Ico]; omega
  by_cases hx : x ∈ Ico (2 ^ r / 2 + 1) (2 ^ r + 1)
  · by_cases hr : HeathBrown.Rough z x
    · simp [hiff.2 hx, hr, hk, hx, roughInd]
    · simp [hr, hx, roughInd]
  · simp [hiff, hx]

theorem mul3_rep (a : ArithmeticFunction ℝ) (z : ℝ) (Y : ℕ) {k₁ k₂ : SlotKind}
    (hk₁ : k₁ ≠ .mob) (hk₂ : k₂ ≠ .mob) (r₁ r₂ N n : ℕ) (hn : n ≠ 0) (hnN : n < N) :
    (a * facAF z Y (k₁, r₁) * facAF z Y (k₂, r₂)) n =
      ∑ s ∈ Ico 1 N, ∑ x ∈ Ico (2 ^ r₁ / 2 + 1) (2 ^ r₁ + 1),
        ∑ y ∈ Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1), if s * x * y = n then
          a s * (k₁.raw x * roughInd z x * (k₂.raw y * roughInd z y)) else 0 := by
  rw [mul3_apply_box a _ _ (fun x hx => ?_) (fun y hy => ?_) hn hnN]
  · refine sum_congr rfl fun s _ => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [facAF_of_ne_mob z Y hk₁, facAF_of_ne_mob z Y hk₂, if_pos hx, if_pos hy]
  · by_contra h; rw [facAF_of_ne_mob z Y hk₁, if_neg h] at hx; exact hx rfl
  · by_contra h; rw [facAF_of_ne_mob z Y hk₂, if_neg h] at hy; exact hy rfl

theorem cells_arith_lo {P α x H u n lo : ℕ} (hP : 1 ≤ P) (hα : P ≤ α) (hx1 : α ≤ x)
    (hx2 : x < α + H) (hn : n = x * u) (hlo : α * u < lo) :
    n * P < lo * (P + H) := by
  have h1 : n * α < lo * (α + H) := by
    calc n * α = x * (α * u) := by rw [hn]; ring
      _ < x * lo := Nat.mul_lt_mul_of_pos_left hlo (by omega)
      _ ≤ (α + H) * lo := Nat.mul_le_mul_right _ hx2.le
      _ = lo * (α + H) := mul_comm _ _
  have h2 : n * P * α < lo * (P + H) * α := by
    calc n * P * α = n * α * P := by ring
      _ < lo * (α + H) * P := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = lo * α * P + lo * H * P := by ring
      _ ≤ lo * α * P + lo * H * α := by gcongr
      _ = lo * (P + H) * α := by ring
  exact Nat.lt_of_mul_lt_mul_right h2

theorem cells_arith_hi {P α x β H u n t : ℕ} (hα : P ≤ α) (hx1 : α ≤ x)
    (hβ : β < α + H) (hn : n = x * u) (ht : t ≤ β * u) :
    t * P ≤ n * (P + H) := by
  have h1 : t * α ≤ n * (α + H) := by
    calc t * α ≤ t * x := Nat.mul_le_mul_left _ hx1
      _ ≤ (β * u) * x := Nat.mul_le_mul_right _ ht
      _ = n * β := by rw [hn]; ring
      _ ≤ n * (α + H) := Nat.mul_le_mul_left _ hβ.le
  rcases Nat.eq_zero_or_pos α with h0 | hpos
  · have : P = 0 := by omega
    subst this; simp
  have h2 : t * P * α ≤ n * (P + H) * α := by
    calc t * P * α = t * α * P := by ring
      _ ≤ n * (α + H) * P := Nat.mul_le_mul_right _ h1
      _ = n * α * P + n * H * P := by ring
      _ ≤ n * α * P + n * H * α := by gcongr
      _ = n * (P + H) * α := by ring
  exact Nat.le_of_mul_le_mul_right h2 hpos

end Goldbach1745928.V7.Transfer
