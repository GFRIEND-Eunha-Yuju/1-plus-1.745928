import Goldbach1745928.V7.Transfer.LargeNMEngine
import Goldbach1745928.V7.Transfer.LargeNMClass2
import Goldbach1745928.V7.Transfer.LargeNMCase
import Goldbach1745928.V7.Transfer.LargeNMNum
import Goldbach1745928.V7.Transfer.LargeNMBoundA

/-!
# V7 `lem:no-medium-slot`: one long factor per slot (shapes of rank one and two)
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem nm_one_long {A δ Cc : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : ℕ) (c : ℕ → ℝ), 1 ≤ Q → (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
      (∀ d, |c d| ≤ Cc) → (∀ d, c d ≠ 0 → d.Coprime N) →
      ∀ (sh : List (SlotKind × ℕ)) (Y : ℕ) (k : SlotKind) (r lo t : ℕ), sh.length ≤ 6 →
        (∀ f ∈ sh, (2 : ℝ) ^ f.2 ≤ 2 * (N : ℝ) ^ (3 * δ)) → k ≠ .mob → t ≤ N →
        |wErr N Q c (cutAF lo t (prodFac (Lichtman.z0 N) Y sh *
          facAF (Lichtman.z0 N) Y (k, r)))| ≤ (N : ℝ) / Real.log N ^ A := by
  obtain ⟨C, hC, heng⟩ := eng_full (ε := 1 / 100) (by norm_num)
  obtain ⟨N₀, hfin⟩ := nm_finish A hδ hδ1 C Cc hC.le
  refine ⟨N₀, fun N hN Q c hQ hQle hc hcop sh Y k r lo t hlen hsh hk ht => ?_⟩
  obtain ⟨h16, hX1, hXN, hbd⟩ := hfin N hN
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hc 0)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQN : Q ≤ N := by
    have : (N : ℝ) ^ (3 / 5 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [Real.rpow_one] at this
    exact_mod_cast hQle.trans this
  set X := 2 * (N : ℝ) ^ (3 * δ)
  set a := prodFac (Lichtman.z0 N) Y sh
  have hS := prodFac_l1 (z := Lichtman.z0 N) (Y := Y) sh hX1 hsh N
  obtain ⟨hS12, hD12⟩ := nm_scale_le hX1 hXN (show sh.length ≤ 12 by omega)
  rw [case1_eq _ _ _ _ _ _ _ N hk ht]
  refine (heng N Q c Cc hQ hQN hc hcop ℕ (Ico 1 N) id (fun s => a s) _ _ _ _ k .one hk
    (by decide) ?_ ?_ ((1 + Real.log X) ^ sh.length) (sh.length + 4) ?_).trans
    (hbd Q hQle hCc _ _ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hS.trans hS12)
      (by have := Real.log_nonneg hX1; positivity) hD12 (by omega))
  · intro σ hσ
    have := (Finset.mem_Ico.1 hσ).1
    exact ⟨this, le_max_of_le_left (Nat.le_add_left 1 _), le_rfl⟩
  · intro σ hσ x hx y hy
    have hσ1 := (Finset.mem_Ico.1 hσ).1
    have := ((mem_box_iff hσ1 r lo t x).1 hx).2.2
    have hy1 : y = 1 := by simp at hy; omega
    subst hy1
    simp only [id, mul_one]
    omega
  · intro n
    refine le_trans (Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left
      (box_sum_le (v := id σ) n (Finset.mem_Ico.1 hσ).1 (le_max_of_le_left (Nat.le_add_left 1 _))
        le_rfl) (abs_nonneg _)) ?_
    exact tau3_le (f := fun s => |a s|) (fun _ => abs_nonneg _)
      (fun s => prodFac_abs_le sh hX1 hsh s) _ _ _ n

theorem nm_rank_two {A δ Cc : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : ℕ) (c : ℕ → ℝ), 1 ≤ Q → (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
      (∀ d, |c d| ≤ Cc) → (∀ d, c d ≠ 0 → d.Coprime N) →
      ∀ (sh₁ sh₂ : List (SlotKind × ℕ)) (Y₁ Y₂ : ℕ) (k₁ k₂ : SlotKind)
        (r₁ r₂ lo₁ t₁ lo₂ t₂ : ℕ), sh₁.length ≤ 6 → sh₂.length ≤ 6 →
        (∀ f ∈ sh₁, (2 : ℝ) ^ f.2 ≤ 2 * (N : ℝ) ^ (3 * δ)) →
        (∀ f ∈ sh₂, (2 : ℝ) ^ f.2 ≤ 2 * (N : ℝ) ^ (3 * δ)) → k₁ ≠ .mob → k₂ ≠ .mob →
        1 ≤ lo₁ → 1 ≤ lo₂ → (t₁ - 1) * (t₂ - 1) < N →
        |wErr N Q c (cutAF lo₁ t₁ (prodFac (Lichtman.z0 N) Y₁ sh₁ *
            facAF (Lichtman.z0 N) Y₁ (k₁, r₁)) *
          cutAF lo₂ t₂ (prodFac (Lichtman.z0 N) Y₂ sh₂ * facAF (Lichtman.z0 N) Y₂ (k₂, r₂)))| ≤
          (N : ℝ) / Real.log N ^ A := by
  obtain ⟨C, hC, heng⟩ := eng_full (ε := 1 / 100) (by norm_num)
  obtain ⟨N₀, hfin⟩ := nm_finish A hδ hδ1 C Cc hC.le
  refine ⟨N₀, fun N hN Q c hQ hQle hc hcop sh₁ sh₂ Y₁ Y₂ k₁ k₂ r₁ r₂ lo₁ t₁ lo₂ t₂ hlen₁ hlen₂
    hsh₁ hsh₂ hk₁ hk₂ hlo₁ hlo₂ hprod => ?_⟩
  obtain ⟨h16, hX1, hXN, hbd⟩ := hfin N hN
  have hpos : 0 ≤ (N : ℝ) / Real.log N ^ A := by
    have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have := Real.rpow_pos_of_pos hlogN A; positivity
  have hcut0 : ∀ (lo t : ℕ) (f : ArithmeticFunction ℝ), t ≤ lo → cutAF lo t f = 0 := by
    intro lo t f h; ext n; rw [cutAF_apply]; simp only [ArithmeticFunction.zero_apply]
    rw [if_neg (by omega)]
  have hw0 : wErr N Q c 0 = 0 := by unfold wErr; simp
  by_cases h₁ : t₁ ≤ lo₁
  · rw [hcut0 _ _ _ h₁, zero_mul, hw0, abs_zero]; exact hpos
  by_cases h₂ : t₂ ≤ lo₂
  · rw [hcut0 _ _ _ h₂, mul_zero, hw0, abs_zero]; exact hpos
  have ht₂ : t₂ ≤ N := by
    have := Nat.le_mul_of_pos_left (t₂ - 1) (show 0 < t₁ - 1 by omega); omega
  have ht₁ : t₁ ≤ N := by
    have := Nat.le_mul_of_pos_right (t₁ - 1) (show 0 < t₂ - 1 by omega); omega
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hc 0)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQN : Q ≤ N := by
    have : (N : ℝ) ^ (3 / 5 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [Real.rpow_one] at this
    exact_mod_cast hQle.trans this
  set X := 2 * (N : ℝ) ^ (3 * δ)
  set a₁ := prodFac (Lichtman.z0 N) Y₁ sh₁
  set a₂ := prodFac (Lichtman.z0 N) Y₂ sh₂
  have hS₁ := prodFac_l1 (z := Lichtman.z0 N) (Y := Y₁) sh₁ hX1 hsh₁ N
  have hS₂ := prodFac_l1 (z := Lichtman.z0 N) (Y := Y₂) sh₂ hX1 hsh₂ N
  obtain ⟨hS12, hD12⟩ := nm_scale_le hX1 hXN (show sh₁.length + sh₂.length ≤ 12 by omega)
  have hL0 : 0 ≤ 1 + Real.log X := by have := Real.log_nonneg hX1; linarith
  have hS : ∑ σ ∈ Ico 1 N ×ˢ Ico 1 N, |a₁ σ.1 * a₂ σ.2| ≤
      (X * (1 + Real.log X)) ^ 12 := by
    rw [Finset.sum_product]
    simp only [abs_mul]
    rw [← Finset.sum_mul_sum]
    refine le_trans ?_ hS12
    rw [pow_add]
    exact mul_le_mul hS₁ hS₂ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (pow_nonneg (by nlinarith) _)
  rw [case3_eq _ _ _ _ _ _ _ _ _ _ _ _ _ N hk₁ hk₂ ht₁ ht₂]
  refine (heng N Q c Cc hQ hQN hc hcop (ℕ × ℕ) (Ico 1 N ×ˢ Ico 1 N) (fun σ => σ.1 * σ.2)
    (fun σ => a₁ σ.1 * a₂ σ.2) _ _ _ _ k₁ k₂ hk₁ hk₂ ?_ ?_
    ((1 + Real.log X) ^ sh₁.length * (1 + Real.log X) ^ sh₂.length)
    (sh₁.length + sh₂.length + 4) ?_).trans
    (hbd Q hQle hCc _ _ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hS
      (by positivity) (by rw [← pow_add]; exact hD12) (by omega))
  · intro σ hσ
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hσ
    exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
      le_max_of_le_left (Nat.le_add_left 1 _), le_max_of_le_left (Nat.le_add_left 1 _)⟩
  · intro σ hσ x hx y hy
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hσ
    have hx' := ((mem_box_iff hσ.1.1 r₁ lo₁ t₁ x).1 hx).2.2
    have hy' := ((mem_box_iff hσ.2.1 r₂ lo₂ t₂ y).1 hy).2.2
    have e : σ.1 * σ.2 * x * y = (σ.1 * x) * (σ.2 * y) := by ring
    rw [e]
    have := Nat.mul_le_mul (show σ.1 * x ≤ t₁ - 1 by omega) (show σ.2 * y ≤ t₂ - 1 by omega)
    omega
  · intro n
    simp only [abs_mul]
    refine le_trans (Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left
      (box_sum_le (v := σ.1 * σ.2) n ?_ (le_max_of_le_left (Nat.le_add_left 1 _))
        (le_max_of_le_left (Nat.le_add_left 1 _))) (by positivity)) ?_
    · rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hσ
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    exact tau4_le (f := fun s => |a₁ s|) (g := fun s => |a₂ s|) (fun _ => abs_nonneg _)
      (fun _ => abs_nonneg _) (fun s => prodFac_abs_le sh₁ hX1 hsh₁ s)
      (fun s => prodFac_abs_le sh₂ hX1 hsh₂ s) _ _ _ n

end Goldbach1745928.V7.Transfer
