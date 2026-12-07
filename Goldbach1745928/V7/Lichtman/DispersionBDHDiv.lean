import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean

/-!
# BDH helpers: `∑_{u ≤ S} τ(u)^{2B}/φ(u)` and `∑_{u ≤ S} 1/φ(u)`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

lemma bdh_sum_tau_div_totient (B : ℕ) {S : ℝ} (hS : 1 ≤ S) :
    ∑ u ∈ Icc 1 ⌊S⌋₊, ((u.divisors.card : ℝ) ^ B) ^ 2 / (u.totient : ℝ) ≤
      (1 + Real.log S) ^ (2 * 2 ^ (2 * B)) := by
  refine le_trans ?_ (sum_fouvryTau_div_totient_le_real (2 ^ (2 * B)) hS)
  rw [show Ioc 0 ⌊S⌋₊ = Icc 1 ⌊S⌋₊ by ext; simp only [mem_Ioc, mem_Icc]; omega]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu0 : u ≠ 0 := by have := (Finset.mem_Icc.mp hu).1; omega
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := fouvryTau_pow_le 2 (2 * B) hu0
  rw [fouvryTau_two] at h
  rw [← pow_mul, mul_comm B 2]
  exact_mod_cast h

lemma bdh_sum_inv_totient {S : ℝ} (hS : 1 ≤ S) :
    ∑ u ∈ Icc 1 ⌊S⌋₊, 1 / (u.totient : ℝ) ≤ (1 + Real.log S) ^ 2 := by
  refine le_trans (le_of_eq ?_) (sum_fouvryTau_div_totient_le_real 1 hS)
  rw [show Ioc 0 ⌊S⌋₊ = Icc 1 ⌊S⌋₊ by ext; simp only [mem_Ioc, mem_Icc]; omega]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu0 : u ≠ 0 := by have := (Finset.mem_Icc.mp hu).1; omega
  rw [fouvryTau_order_one hu0, Nat.cast_one]

end Goldbach1745928.V7.Lichtman
