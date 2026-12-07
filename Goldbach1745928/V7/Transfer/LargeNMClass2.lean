import Goldbach1745928.V7.Transfer.LargeNMClass

/-!
# V7 `lem:no-medium-slot`: divisor bounds for rectangle weights
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem mul_apply_nonneg {F G : ArithmeticFunction ℝ} (hF : ∀ n, 0 ≤ F n)
    (hG : ∀ n, 0 ≤ G n) (n : ℕ) : 0 ≤ (F * G) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (hF _) (hG _)

theorem pair_le (F G : ArithmeticFunction ℝ) (hF : ∀ n, 0 ≤ F n) (hG : ∀ n, 0 ≤ G n)
    (T : Finset (ℕ × ℕ)) (m : ℕ) :
    ∑ σ ∈ T.filter (fun σ => σ.1 * σ.2 = m), F σ.1 * G σ.2 ≤ (F * G) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [ArithmeticFunction.map_zero]
    refine le_of_eq (Finset.sum_eq_zero fun σ hσ => ?_)
    rcases mul_eq_zero.1 (Finset.mem_filter.1 hσ).2 with h | h <;> simp [h]
  · rw [ArithmeticFunction.mul_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun σ hσ => Nat.mem_divisorsAntidiagonal.2 ⟨(Finset.mem_filter.1 hσ).2, hm⟩)
      (fun σ _ _ => mul_nonneg (hF _) (hG _))

theorem group_le (F G : ArithmeticFunction ℝ) (hF : ∀ n, 0 ≤ F n) (hG : ∀ n, 0 ≤ G n)
    (Ψ : ℕ → ℝ) (hΨ : ∀ m, 0 ≤ Ψ m) (T : Finset (ℕ × ℕ)) :
    ∑ σ ∈ T, F σ.1 * G σ.2 * Ψ (σ.1 * σ.2) ≤
      ∑ m ∈ T.image (fun σ => σ.1 * σ.2), (F * G) m * Ψ m := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : ℕ × ℕ => σ.1 * σ.2)
    (t := T.image fun σ => σ.1 * σ.2) (fun σ h => Finset.mem_image_of_mem _ h)]
  refine Finset.sum_le_sum fun m _ => ?_
  calc ∑ σ ∈ T.filter (fun σ => σ.1 * σ.2 = m), F σ.1 * G σ.2 * Ψ (σ.1 * σ.2)
      = (∑ σ ∈ T.filter (fun σ => σ.1 * σ.2 = m), F σ.1 * G σ.2) * Ψ m := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pair_le F G hF hG T m) (hΨ m)

theorem lin_le (F H : ArithmeticFunction ℝ) (hF : ∀ n, 0 ≤ F n) (hH : ∀ n, 0 ≤ H n)
    (I Y : Finset ℕ) (n : ℕ) :
    ∑ m ∈ I, F m * ∑ y ∈ Y, (if m * y = n then H y else 0) ≤ (F * H) n := by
  calc _ = ∑ σ ∈ (I ×ˢ Y).filter (fun σ => σ.1 * σ.2 = n), F σ.1 * H σ.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
    _ ≤ _ := pair_le F H hF hH _ n

theorem triple_le (F G H : ArithmeticFunction ℝ) (hF : ∀ n, 0 ≤ F n) (hG : ∀ n, 0 ≤ G n)
    (hH : ∀ n, 0 ≤ H n) (S X Y : Finset ℕ) (n : ℕ) :
    ∑ s ∈ S, F s * ∑ x ∈ X, ∑ y ∈ Y, (if s * x * y = n then G x * H y else 0) ≤
      (F * G * H) n := by
  set Ψ : ℕ → ℝ := fun m => ∑ y ∈ Y, if m * y = n then H y else 0
  have hΨ : ∀ m, 0 ≤ Ψ m := fun m => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact hH y
    · exact le_rfl
  calc _ = ∑ σ ∈ S ×ˢ X, F σ.1 * G σ.2 * Ψ (σ.1 * σ.2) := by
        rw [Finset.sum_product]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Ψ, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ ≤ _ := group_le F G hF hG Ψ hΨ _
    _ ≤ _ := lin_le (F * G) H (mul_apply_nonneg hF hG) hH _ Y n

/-- Divisor bound for the weights of a rectangle combination with one short variable. -/
theorem tau3_le {f : ℕ → ℝ} {K : ℝ} {r : ℕ} (hf0 : ∀ s, 0 ≤ f s)
    (hf : ∀ s, f s ≤ K * (fouvryTau r s : ℝ)) (S X Y : Finset ℕ) (n : ℕ) :
    ∑ s ∈ S, f s * ∑ x ∈ X, ∑ y ∈ Y,
      (if s * x * y = n then (x.divisors.card : ℝ) * y.divisors.card else 0) ≤
      K * (fouvryTau (r + 4) n : ℝ) := by
  set T : ℕ → ArithmeticFunction ℝ := fun k => ↑(fouvryTau k)
  have hT : ∀ k m, T k m = (fouvryTau k m : ℝ) := fun _ _ => ArithmeticFunction.natCoe_apply
  have hT0 : ∀ k m, 0 ≤ T k m := fun k m => by rw [hT]; exact Nat.cast_nonneg _
  have hT2 : ∀ x : ℕ, (x.divisors.card : ℝ) = T 2 x := fun x => by rw [hT, fouvryTau_two]
  have hK : 0 ≤ K := by simpa using (hf0 1).trans (hf 1)
  have e : fouvryTau (r + 4) = fouvryTau r * fouvryTau 2 * fouvryTau 2 := by
    unfold fouvryTau; rw [← pow_add, ← pow_add]
  set Φ : ℕ → ℝ := fun s => ∑ x ∈ X, ∑ y ∈ Y, if s * x * y = n then T 2 x * T 2 y else 0
  have hΦ : ∀ s, 0 ≤ Φ s := fun s => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact mul_nonneg (hT0 _ _) (hT0 _ _)
    · exact le_rfl
  simp only [hT2]
  calc ∑ s ∈ S, f s * Φ s ≤ ∑ s ∈ S, K * T r s * Φ s :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (by rw [hT]; exact hf s) (hΦ s)
    _ = K * ∑ s ∈ S, T r s * Φ s := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ K * (T r * T 2 * T 2) n :=
        mul_le_mul_of_nonneg_left (triple_le _ _ _ (hT0 r) (hT0 2) (hT0 2) S X Y n) hK
    _ = _ := by
        simp only [T]; rw [← ArithmeticFunction.natCoe_mul, ← ArithmeticFunction.natCoe_mul, ← e,
          ArithmeticFunction.natCoe_apply]

/-- The same with two short variables. -/
theorem tau4_le {f g : ℕ → ℝ} {K L : ℝ} {r r' : ℕ} (hf0 : ∀ s, 0 ≤ f s) (hg0 : ∀ s, 0 ≤ g s)
    (hf : ∀ s, f s ≤ K * (fouvryTau r s : ℝ)) (hg : ∀ s, g s ≤ L * (fouvryTau r' s : ℝ))
    (S : Finset (ℕ × ℕ)) (X Y : Finset ℕ) (n : ℕ) :
    ∑ σ ∈ S, f σ.1 * g σ.2 * ∑ x ∈ X, ∑ y ∈ Y,
      (if σ.1 * σ.2 * x * y = n then (x.divisors.card : ℝ) * y.divisors.card else 0) ≤
      K * L * (fouvryTau (r + r' + 4) n : ℝ) := by
  set T : ℕ → ArithmeticFunction ℝ := fun k => ↑(fouvryTau k)
  have hT : ∀ k m, T k m = (fouvryTau k m : ℝ) := fun _ _ => ArithmeticFunction.natCoe_apply
  have hT0 : ∀ k m, 0 ≤ T k m := fun k m => by rw [hT]; exact Nat.cast_nonneg _
  have hT2 : ∀ x : ℕ, (x.divisors.card : ℝ) = T 2 x := fun x => by rw [hT, fouvryTau_two]
  have hK : 0 ≤ K := by simpa using (hf0 1).trans (hf 1)
  have hL : 0 ≤ L := by simpa using (hg0 1).trans (hg 1)
  have e : fouvryTau (r + r' + 4) =
      fouvryTau r * fouvryTau r' * fouvryTau 2 * fouvryTau 2 := by
    unfold fouvryTau; rw [← pow_add, ← pow_add, ← pow_add]
  set Φ : ℕ → ℝ := fun s => ∑ x ∈ X, ∑ y ∈ Y, if s * x * y = n then T 2 x * T 2 y else 0
  have hΦ : ∀ s, 0 ≤ Φ s := fun s => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact mul_nonneg (hT0 _ _) (hT0 _ _)
    · exact le_rfl
  simp only [hT2]
  calc ∑ σ ∈ S, f σ.1 * g σ.2 * Φ (σ.1 * σ.2)
      ≤ ∑ σ ∈ S, K * T r σ.1 * (L * T r' σ.2) * Φ (σ.1 * σ.2) := by
        refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right ?_ (hΦ _)
        exact mul_le_mul (by rw [hT]; exact hf _) (by rw [hT]; exact hg _) (hg0 _)
          (mul_nonneg hK (hT0 _ _))
    _ = K * L * ∑ σ ∈ S, T r σ.1 * T r' σ.2 * Φ (σ.1 * σ.2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ K * L * ∑ m ∈ S.image (fun σ => σ.1 * σ.2), (T r * T r') m * Φ m :=
        mul_le_mul_of_nonneg_left (group_le _ _ (hT0 r) (hT0 r') Φ hΦ S) (mul_nonneg hK hL)
    _ ≤ K * L * (T r * T r' * T 2 * T 2) n :=
        mul_le_mul_of_nonneg_left (triple_le _ _ _ (mul_apply_nonneg (hT0 r) (hT0 r'))
          (hT0 2) (hT0 2) _ X Y n) (mul_nonneg hK hL)
    _ = _ := by
        simp only [T]
        rw [← ArithmeticFunction.natCoe_mul, ← ArithmeticFunction.natCoe_mul,
          ← ArithmeticFunction.natCoe_mul, ← e, ArithmeticFunction.natCoe_apply]

end Goldbach1745928.V7.Transfer
