import Goldbach1745928.V7.Transfer.LargeNMCellsB

/-!
# V7 `lem:no-medium-slot`: two long factors in one slot

Cut the first long variable `x ∈ (2^r₁/2, 2^r₁]` into cells `[cA j, cB j)` of length `H`;
in cell `j` replace `lo ≤ s x y < t` by `lo ≤ s·cA·y` and `s·(cB-1)·y < t` (a rectangle).
The difference is nonnegative termwise and supported near `lo` and `t`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

def cA (r H j : ℕ) : ℕ := 2 ^ r / 2 + 1 + j * H

def cB (r H j : ℕ) : ℕ := min (2 ^ r / 2 + 1 + (j + 1) * H) (2 ^ r + 1)

/-- The rectangle approximation. -/
noncomputable def cellMain (a : ArithmeticFunction ℝ) (z : ℝ) (k₁ k₂ : SlotKind)
    (r₁ r₂ lo t N H J : ℕ) : ArithmeticFunction ℝ :=
  engF (Ico 1 N ×ˢ range J) (fun σ => σ.1) (fun σ => a σ.1)
    (fun σ => cA r₁ H σ.2) (fun σ => cB r₁ H σ.2)
    (fun σ => max (2 ^ r₂ / 2 + 1) ((lo + σ.1 * cA r₁ H σ.2 - 1) / (σ.1 * cA r₁ H σ.2)))
    (fun σ => min (2 ^ r₂ + 1)
      ((t + σ.1 * (cB r₁ H σ.2 - 1) - 1) / (σ.1 * (cB r₁ H σ.2 - 1))))
    k₁.raw k₂.raw (roughInd z)

/-- The `y`-range of the rectangle with base `s` and `x`-bounds `α ≤ x ≤ β`. -/
def cellD (r₂ lo t s α β : ℕ) : Finset ℕ :=
  Ico (max (2 ^ r₂ / 2 + 1) ((lo + s * α - 1) / (s * α)))
    (min (2 ^ r₂ + 1) ((t + s * β - 1) / (s * β)))

theorem cellD_sub (r₂ lo t s α β : ℕ) : cellD r₂ lo t s α β ⊆ Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1) :=
  fun y hy => by simp only [cellD, mem_Ico, max_le_iff, lt_min_iff] at hy ⊢; omega

theorem mem_cellD {r₂ lo t s α β y : ℕ} (hs : 1 ≤ s) (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    y ∈ cellD r₂ lo t s α β ↔
      y ∈ Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1) ∧ lo ≤ s * α * y ∧ s * β * y < t := by
  have h1 : 1 ≤ s * α := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 1 ≤ s * β := Nat.one_le_iff_ne_zero.2 (by positivity)
  simp only [cellD, mem_Ico, max_le_iff, lt_min_iff, cells_ceilDiv_le_iff h1,
    cells_lt_ceilDiv_iff h2]
  tauto

/-- The cell of `x`: `α ≤ x ≤ β < α + H`, `α ≥ 2^r/2+1`. -/
theorem cell_facts {r H x : ℕ} (hH : 1 ≤ H) (hx : x ∈ Ico (2 ^ r / 2 + 1) (2 ^ r + 1)) :
    2 ^ r / 2 + 1 ≤ cA r H ((x - (2 ^ r / 2 + 1)) / H) ∧
      cA r H ((x - (2 ^ r / 2 + 1)) / H) ≤ x ∧ x ≤ cB r H ((x - (2 ^ r / 2 + 1)) / H) - 1 ∧
      cB r H ((x - (2 ^ r / 2 + 1)) / H) - 1 < cA r H ((x - (2 ^ r / 2 + 1)) / H) + H := by
  have h := (cellG_mem (P' := 2 ^ r + 1) hH).2 ⟨hx, rfl⟩
  generalize (x - (2 ^ r / 2 + 1)) / H = j at h ⊢
  simp only [mem_Ico, lt_min_iff] at h
  have e : (j + 1) * H = j * H + H := by ring
  simp only [cA, cB]
  omega

theorem cells_mul_sum_subset {D T : Finset ℕ} (hD : D ⊆ T) (c : ℝ) (p : ℕ → Prop) [DecidablePred p]
    (w : ℕ → ℝ) :
    c * ∑ y ∈ D, (if p y then w y else 0) = ∑ y ∈ T, if p y ∧ y ∈ D then c * w y else 0 := by
  rw [mul_sum, ← inter_eq_right.mpr hD, ← sum_ite_mem]
  refine sum_congr rfl fun y _ => ?_
  by_cases h1 : p y <;> by_cases h2 : y ∈ D
  · simp [h1, h2, hD h2]
  all_goals simp [h1, h2]

theorem cellMain_rep (a : ArithmeticFunction ℝ) (z : ℝ) (k₁ k₂ : SlotKind)
    (r₁ r₂ lo t N H J : ℕ) (hH : 1 ≤ H) (hJ : 2 ^ r₁ + 1 ≤ 2 ^ r₁ / 2 + 1 + J * H) {n : ℕ}
    (hn : n ≠ 0) :
    cellMain a z k₁ k₂ r₁ r₂ lo t N H J n = ∑ s ∈ Ico 1 N, ∑ x ∈ Ico (2 ^ r₁ / 2 + 1) (2 ^ r₁ + 1),
      ∑ y ∈ Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1), if s * x * y = n ∧
        y ∈ cellD r₂ lo t s (cA r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H))
          (cB r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H) - 1) then
        a s * (k₁.raw x * roughInd z x * (k₂.raw y * roughInd z y)) else 0 := by
  rw [cellMain, engF_apply, if_neg hn, sum_product]
  refine sum_congr rfl fun s _ => ?_
  have h1 : ∀ j ∈ range J, (a s * ∑ x ∈ Ico (cA r₁ H j) (cB r₁ H j),
      ∑ y ∈ cellD r₂ lo t s (cA r₁ H j) (cB r₁ H j - 1),
        if s * x * y = n then k₁.raw x * roughInd z x * (k₂.raw y * roughInd z y) else 0) =
      ∑ x ∈ Ico (2 ^ r₁ / 2 + 1) (2 ^ r₁ + 1), if x ∈ Ico (cA r₁ H j) (cB r₁ H j) then
        ∑ y ∈ Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1), (if s * x * y = n ∧
          y ∈ cellD r₂ lo t s (cA r₁ H j) (cB r₁ H j - 1) then
          a s * (k₁.raw x * roughInd z x * (k₂.raw y * roughInd z y)) else 0) else 0 := by
    intro j _
    have hsub : Ico (cA r₁ H j) (cB r₁ H j) ⊆ Ico (2 ^ r₁ / 2 + 1) (2 ^ r₁ + 1) :=
      fun x hx => ((cellG_mem hH).1 hx).1
    rw [mul_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    exact sum_congr rfl fun x _ => cells_mul_sum_subset (cellD_sub _ _ _ _ _ _) _ _ _
  refine (sum_congr rfl h1).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  exact sum_cells_eq hH hJ hx (fun j => ∑ y ∈ Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1),
    if s * x * y = n ∧ y ∈ cellD r₂ lo t s (cA r₁ H j) (cB r₁ H j - 1) then
      a s * (k₁.raw x * roughInd z x * (k₂.raw y * roughInd z y)) else 0)

theorem abs_roughInd_le (z : ℝ) (n : ℕ) : |roughInd z n| ≤ 1 := by
  unfold roughInd; split_ifs <;> simp

theorem cell_diff_rep (a : ArithmeticFunction ℝ) (z : ℝ) (Y : ℕ) (k₁ k₂ : SlotKind)
    (r₁ r₂ lo t N H J : ℕ) (hk₁ : k₁ ≠ .mob) (hk₂ : k₂ ≠ .mob) (ht : t ≤ N) (hH : 1 ≤ H)
    (hJ : 2 ^ r₁ + 1 ≤ 2 ^ r₁ / 2 + 1 + J * H) {n : ℕ} (hn : n ≠ 0) :
    cutAF lo t (a * facAF z Y (k₁, r₁) * facAF z Y (k₂, r₂)) n -
      cellMain a z k₁ k₂ r₁ r₂ lo t N H J n =
      ∑ s ∈ Ico 1 N, ∑ x ∈ Ico (2 ^ r₁ / 2 + 1) (2 ^ r₁ + 1),
        ∑ y ∈ Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1), if s * x * y = n ∧ (lo ≤ n ∧ n < t) ∧
          y ∉ cellD r₂ lo t s (cA r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H))
            (cB r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H) - 1) then
          a s * (k₁.raw x * roughInd z x * (k₂.raw y * roughInd z y)) else 0 := by
  have hin : ∀ s ∈ Ico 1 N, ∀ x ∈ Ico (2 ^ r₁ / 2 + 1) (2 ^ r₁ + 1), ∀ y,
      s * x * y = n → y ∈ cellD r₂ lo t s (cA r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H))
        (cB r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H) - 1) → lo ≤ n ∧ n < t := by
    intro s hs x hx y hE hD
    obtain ⟨f1, f2, f3, f4⟩ := cell_facts hH hx
    have hP : 1 ≤ 2 ^ r₁ / 2 + 1 := Nat.le_add_left _ _
    rw [mem_cellD (mem_Ico.1 hs).1 (by omega) (by omega)] at hD
    obtain ⟨_, d1, d2⟩ := hD
    subst hE
    exact ⟨d1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f2)),
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f3)) d2⟩
  rw [cutAF_apply, cellMain_rep a z k₁ k₂ r₁ r₂ lo t N H J hH hJ hn]
  split_ifs with hC
  · rw [mul3_rep a z Y hk₁ hk₂ r₁ r₂ N n hn (by omega), ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hE : s * x * y = n <;>
      by_cases hD : y ∈ cellD r₂ lo t s (cA r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H))
        (cB r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H) - 1) <;> simp [hE, hD, hC]
  · rw [sum_eq_zero fun s hs => sum_eq_zero fun x hx => sum_eq_zero fun y _ =>
      if_neg fun h => hC (hin s hs x hx y h.1 h.2), sub_zero]
    exact (sum_eq_zero fun s _ => sum_eq_zero fun x _ => sum_eq_zero fun y _ =>
      if_neg fun h => hC h.2.1).symm

theorem cell_supp (a : ArithmeticFunction ℝ) (z : ℝ) (Y : ℕ) (k₁ k₂ : SlotKind)
    (r₁ r₂ lo t N H J : ℕ) (hk₁ : k₁ ≠ .mob) (hk₂ : k₂ ≠ .mob) (ht : t ≤ N) (hH : 1 ≤ H)
    (hJ : 2 ^ r₁ + 1 ≤ 2 ^ r₁ / 2 + 1 + J * H) (n : ℕ)
    (hn : cutAF lo t (a * facAF z Y (k₁, r₁) * facAF z Y (k₂, r₂)) n -
      cellMain a z k₁ k₂ r₁ r₂ lo t N H J n ≠ 0) :
    lo ≤ n ∧ n < t ∧ (n * (2 ^ r₁ / 2 + 1) < lo * (2 ^ r₁ / 2 + 1 + H) ∨
      t * (2 ^ r₁ / 2 + 1) ≤ n * (2 ^ r₁ / 2 + 1 + H)) := by
  have hn0 : n ≠ 0 := by rintro rfl; apply hn; simp only [ArithmeticFunction.map_zero, sub_zero]
  rw [cell_diff_rep a z Y k₁ k₂ r₁ r₂ lo t N H J hk₁ hk₂ ht hH hJ hn0] at hn
  obtain ⟨s, hs, h1⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨x, hx, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨y, hy, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  by_cases hcond : s * x * y = n ∧ (lo ≤ n ∧ n < t) ∧
      y ∉ cellD r₂ lo t s (cA r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H))
        (cB r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H) - 1)
  swap
  · exact absurd (if_neg hcond) h3
  obtain ⟨hE, ⟨hlo, hlt⟩, hD⟩ := hcond
  refine ⟨hlo, hlt, ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := cell_facts hH hx
  have hP : 1 ≤ 2 ^ r₁ / 2 + 1 := Nat.le_add_left _ _
  have hs1 := (mem_Ico.1 hs).1
  rw [mem_cellD hs1 (by omega) (by omega)] at hD
  generalize cA r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H) = α at f1 f2 f3 f4 hD
  generalize cB r₁ H ((x - (2 ^ r₁ / 2 + 1)) / H) - 1 = β at f1 f2 f3 f4 hD
  have hnx : n = x * (s * y) := by rw [← hE]; ring
  by_cases hA : lo ≤ s * α * y
  · right
    have : t ≤ β * (s * y) := by
      rw [show β * (s * y) = s * β * y by ring]
      by_contra h'; exact hD ⟨hy, hA, by omega⟩
    exact cells_arith_hi f1 f2 (by omega) hnx this
  · left
    exact cells_arith_lo (by omega) f1 f2 (by omega) hnx
      (by rw [show α * (s * y) = s * α * y by ring]; omega)

theorem cell_abs (a : ArithmeticFunction ℝ) (z : ℝ) (Y : ℕ) (k₁ k₂ : SlotKind)
    (r₁ r₂ lo t N H J : ℕ) (hk₁ : k₁ ≠ .mob) (hk₂ : k₂ ≠ .mob) (ht : t ≤ N) (hH : 1 ≤ H)
    (hJ : 2 ^ r₁ + 1 ≤ 2 ^ r₁ / 2 + 1 + J * H) (n : ℕ) :
    |cutAF lo t (a * facAF z Y (k₁, r₁) * facAF z Y (k₂, r₂)) n -
      cellMain a z k₁ k₂ r₁ r₂ lo t N H J n| ≤
      ∑ s ∈ Ico 1 N, |a s| * ∑ x ∈ Ico (2 ^ r₁ / 2 + 1) (2 ^ r₁ + 1),
        ∑ y ∈ Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1),
          (if s * x * y = n then |k₁.raw x| * |k₂.raw y| else 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ArithmeticFunction.map_zero, ArithmeticFunction.map_zero, sub_zero, abs_zero]
    exact sum_nonneg fun s _ => mul_nonneg (abs_nonneg _) (sum_nonneg fun x _ =>
      sum_nonneg fun y _ => by split_ifs <;> positivity)
  rw [cell_diff_rep a z Y k₁ k₂ r₁ r₂ lo t N H J hk₁ hk₂ ht hH hJ hn]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [mul_ite, mul_zero]
  split_ifs with h1 h2 h2
  · simp only [abs_mul]
    have hx := abs_roughInd_le z x
    have hy := abs_roughInd_le z y
    calc |a s| * (|k₁.raw x| * |roughInd z x| * (|k₂.raw y| * |roughInd z y|))
        = |a s| * (|k₁.raw x| * |k₂.raw y|) * (|roughInd z x| * |roughInd z y|) := by ring
      _ ≤ |a s| * (|k₁.raw x| * |k₂.raw y|) * 1 := by
          gcongr; exact mul_le_one₀ hx (abs_nonneg _) hy
      _ = _ := mul_one _
  · exact absurd h1.1 h2
  · rw [abs_zero]; positivity
  · rw [abs_zero]

/-- Cells are disjoint: weights of the rectangle combination are dominated by the full box. -/
theorem cell_tau (a : ArithmeticFunction ℝ) (r₁ N H J : ℕ) (A₂ B₂ : ℕ × ℕ → ℕ) (Ys : Finset ℕ)
    (hY : ∀ σ, Ico (A₂ σ) (B₂ σ) ⊆ Ys)
    (f g : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) (n : ℕ) :
    ∑ σ ∈ Ico 1 N ×ˢ range J, |a σ.1| * ∑ x ∈ Ico (cA r₁ H σ.2) (cB r₁ H σ.2),
        ∑ y ∈ Ico (A₂ σ) (B₂ σ), (if σ.1 * x * y = n then f x * g y else 0) ≤
      ∑ s ∈ Ico 1 N, |a s| * ∑ x ∈ Ico (2 ^ r₁ / 2 + 1) (2 ^ r₁ + 1),
        ∑ y ∈ Ys, (if s * x * y = n then f x * g y else 0) := by
  rw [sum_product]
  refine sum_le_sum fun s _ => ?_
  dsimp only
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hnn : ∀ x y, 0 ≤ (if s * x * y = n then f x * g y else 0) := fun x y => by
    split_ifs
    · exact mul_nonneg (hf x) (hg y)
    · exact le_rfl
  calc _ ≤ ∑ j ∈ range J, ∑ x ∈ Ico (cA r₁ H j) (cB r₁ H j),
        ∑ y ∈ Ys, (if s * x * y = n then f x * g y else 0) :=
        sum_le_sum fun j _ => sum_le_sum fun x _ =>
          sum_le_sum_of_subset_of_nonneg (hY _) fun y _ _ => hnn x y
    _ ≤ _ := sum_cells_le _ fun x => sum_nonneg fun y _ => hnn x y

end Goldbach1745928.V7.Transfer
