import Goldbach1745928.V7.Transfer.LargeNMEngine
import Goldbach1745928.V7.Transfer.LargeNMClass2
import Goldbach1745928.V7.Transfer.LargeNMCells
import Goldbach1745928.V7.Transfer.LargeTau
import Goldbach1745928.V7.Transfer.LargeMT2

/-!
# V7 `lem:no-medium-slot`: two long factors in one slot, combinatorial helpers
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem nm2_ge (r₁ r₂ lo N H J : ℕ) : ∀ σ ∈ Ico 1 N ×ˢ range J, 1 ≤ σ.1 ∧ 1 ≤ cA r₁ H σ.2 ∧
    1 ≤ max (2 ^ r₂ / 2 + 1) ((lo + σ.1 * cA r₁ H σ.2 - 1) / (σ.1 * cA r₁ H σ.2)) := by
  intro σ hσ
  have := (mem_Ico.1 (mem_product.1 hσ).1).1
  exact ⟨this, Nat.le_add_right_of_le (Nat.le_add_left _ _),
    le_max_of_le_left (Nat.le_add_left _ _)⟩

theorem nm2_lt (r₁ r₂ lo t N H J : ℕ) (ht : t ≤ N) : ∀ σ ∈ Ico 1 N ×ˢ range J,
    ∀ x ∈ Ico (cA r₁ H σ.2) (cB r₁ H σ.2),
    ∀ y ∈ Ico (max (2 ^ r₂ / 2 + 1) ((lo + σ.1 * cA r₁ H σ.2 - 1) / (σ.1 * cA r₁ H σ.2)))
      (min (2 ^ r₂ + 1) ((t + σ.1 * (cB r₁ H σ.2 - 1) - 1) / (σ.1 * (cB r₁ H σ.2 - 1)))),
      σ.1 * x * y < N := by
  intro σ hσ x hx y hy
  have hs := (mem_Ico.1 (mem_product.1 hσ).1).1
  obtain ⟨hx1, hx2⟩ := mem_Ico.1 hx
  have hA : 1 ≤ cA r₁ H σ.2 := Nat.le_add_right_of_le (Nat.le_add_left _ _)
  have hβ : x ≤ cB r₁ H σ.2 - 1 := by omega
  have hsβ : 1 ≤ σ.1 * (cB r₁ H σ.2 - 1) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hy2 := (lt_min_iff.1 (mem_Ico.1 hy).2).2
  rw [cells_lt_ceilDiv_iff hsβ] at hy2
  calc σ.1 * x * y ≤ σ.1 * (cB r₁ H σ.2 - 1) * y :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hβ)
    _ < t := hy2
    _ ≤ N := ht

theorem nm2_tau_mono {k : ℕ} (hk : k ≤ 10) (n : ℕ) :
    (fouvryTau k n : ℝ) ≤ (fouvryTau 10 n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact_mod_cast fouvryTau_mono_order hk hn

theorem nm2_div (a : ArithmeticFunction ℝ) {K : ℝ} {len : ℕ} (hlen : len ≤ 6) (hK : 0 ≤ K)
    (ha : ∀ s, |a s| ≤ K * (fouvryTau len s : ℝ)) (r₁ r₂ lo t N H J : ℕ) (n : ℕ) :
    ∑ σ ∈ Ico 1 N ×ˢ range J, |a σ.1| * ∑ x ∈ Ico (cA r₁ H σ.2) (cB r₁ H σ.2),
      ∑ y ∈ Ico (max (2 ^ r₂ / 2 + 1) ((lo + σ.1 * cA r₁ H σ.2 - 1) / (σ.1 * cA r₁ H σ.2)))
        (min (2 ^ r₂ + 1) ((t + σ.1 * (cB r₁ H σ.2 - 1) - 1) / (σ.1 * (cB r₁ H σ.2 - 1)))),
        (if σ.1 * x * y = n then (x.divisors.card : ℝ) * y.divisors.card else 0) ≤
      K * (fouvryTau 10 n : ℝ) := by
  refine (cell_tau a r₁ N H J _ _ (Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1)) (fun σ y hy => ?_)
    (fun x => (x.divisors.card : ℝ)) (fun y => (y.divisors.card : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) n).trans ?_
  · simp only [mem_Ico, max_le_iff, lt_min_iff] at hy ⊢; omega
  refine (tau3_le (f := fun s => |a s|) (fun s => abs_nonneg _) ha _ _ _ n).trans ?_
  exact mul_le_mul_of_nonneg_left (nm2_tau_mono (by omega) n) hK

theorem nm2_errpt (a : ArithmeticFunction ℝ) (k₁ k₂ : SlotKind) {K : ℝ} {len : ℕ}
    (hlen : len ≤ 6) (hK : 0 ≤ K) (ha : ∀ s, |a s| ≤ K * (fouvryTau len s : ℝ))
    (r₁ r₂ N : ℕ) {n : ℕ} (hn : n < N) :
    ∑ s ∈ Ico 1 N, |a s| * ∑ x ∈ Ico (2 ^ r₁ / 2 + 1) (2 ^ r₁ + 1),
        ∑ y ∈ Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1),
          (if s * x * y = n then |k₁.raw x| * |k₂.raw y| else 0) ≤
      (1 + Real.log N) ^ 2 * K * (fouvryTau 10 n : ℝ) := by
  set Lg := 1 + Real.log N
  have hLg : 0 ≤ Lg := by have := Real.log_natCast_nonneg N; linarith
  calc _ ≤ ∑ s ∈ Ico 1 N, |a s| * ∑ x ∈ Ico (2 ^ r₁ / 2 + 1) (2 ^ r₁ + 1),
        ∑ y ∈ Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1),
          Lg ^ 2 * (if s * x * y = n then (x.divisors.card : ℝ) * y.divisors.card else 0) := by
        refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
          (sum_le_sum fun x hx => sum_le_sum fun y hy => ?_) (abs_nonneg _)
        split_ifs with h
        · have hs1 := (mem_Ico.1 hs).1
          have hx1 : 1 ≤ x := le_trans (Nat.le_add_left _ _) (mem_Ico.1 hx).1
          have hy1 : 1 ≤ y := le_trans (Nat.le_add_left _ _) (mem_Ico.1 hy).1
          have hxn : 1 * x * 1 ≤ s * x * y :=
            Nat.mul_le_mul (Nat.mul_le_mul hs1 le_rfl) (by omega)
          have hyn : 1 * 1 * y ≤ s * x * y :=
            Nat.mul_le_mul (Nat.mul_le_mul hs1 (by omega)) le_rfl
          have h1 := raw_abs_le (k := k₁) (N := N) (x := x) (by omega) (by omega)
          have h2 := raw_abs_le (k := k₂) (N := N) (x := y) (by omega) (by omega)
          have t1 := one_le_card_divisors (x := x) (by omega)
          have t2 := one_le_card_divisors (x := y) (by omega)
          calc |k₁.raw x| * |k₂.raw y| ≤ Lg * Lg := mul_le_mul h1 h2 (abs_nonneg _) hLg
            _ = Lg ^ 2 * 1 := by ring
            _ ≤ Lg ^ 2 * ((x.divisors.card : ℝ) * y.divisors.card) := by
                gcongr; nlinarith
        · simp
    _ = Lg ^ 2 * ∑ s ∈ Ico 1 N, |a s| * ∑ x ∈ Ico (2 ^ r₁ / 2 + 1) (2 ^ r₁ + 1),
        ∑ y ∈ Ico (2 ^ r₂ / 2 + 1) (2 ^ r₂ + 1),
          (if s * x * y = n then (x.divisors.card : ℝ) * y.divisors.card else 0) := by
        simp only [mul_sum]
        exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ ≤ Lg ^ 2 * (K * (fouvryTau (len + 4) n : ℝ)) := mul_le_mul_of_nonneg_left
        (tau3_le (f := fun s => |a s|) (fun s => abs_nonneg _) ha _ _ _ n) (by positivity)
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (nm2_tau_mono (by omega) n) (by positivity)

theorem nm2_count (N lo t P H : ℕ) (hP : 1 ≤ P) (ht : t ≤ N) :
    ((range N).filter (fun n => lo ≤ n ∧ n < t ∧
      (n * P < lo * (P + H) ∨ t * P ≤ n * (P + H)))).card ≤ 2 * (N * H / P) + 1 := by
  set M := N * H / P
  have hsub : (range N).filter (fun n => lo ≤ n ∧ n < t ∧
      (n * P < lo * (P + H) ∨ t * P ≤ n * (P + H))) ⊆ Ico lo (lo + M + 1) ∪ Ico (t - M) t := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨-, hlo, hnt, h⟩ := hn
    rw [mem_union, mem_Ico, mem_Ico]
    rcases h with h | h
    · left
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
      have h1 : d * P < lo * H := by nlinarith
      have h2 : d * P ≤ N * H := le_trans h1.le (Nat.mul_le_mul_right _ (by omega))
      have : d ≤ M := (Nat.le_div_iff_mul_le hP).2 h2
      omega
    · right
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hnt
      rw [hd] at h
      have h1 : (d + 1) * P ≤ n * H := by nlinarith
      have h2 : (d + 1) * P ≤ N * H := le_trans h1 (Nat.mul_le_mul_right _ (by omega))
      have : d + 1 ≤ M := (Nat.le_div_iff_mul_le hP).2 h2
      omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico, Nat.card_Ico]; omega

end Goldbach1745928.V7.Transfer
