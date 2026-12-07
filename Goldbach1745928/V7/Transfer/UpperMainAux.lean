import Goldbach1745928.V7.Transfer.UpperParams
import Goldbach1745928.V7.Transfer.UpperBadBox
import Goldbach1745928.V7.Transfer.UpperBoxOk
import Goldbach1745928.V7.Transfer.UpperGoodSum
import Goldbach1745928.V7.Transfer.UpperKProof
import Goldbach1745928.V7.Transfer.UpperValProof
import Goldbach1745928.V7.Transfer.UpperBadE3
import Goldbach1745928.V7.Transfer.UpperIntProof
import Goldbach1745928.V7.Transfer.UpperIgdProof

/-!
# Upper certificate (A): small helpers for the final assembly
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem SpG_self_empty {n m₀ : ℕ} (hn : 0 < n) (cap : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    SpG n m₀ ((m₀ : ℝ) / n) cap j = ∅ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [SpG, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  rintro idx - ⟨hm, -, hZ, -⟩
  have i0 : Fin j := ⟨0, hj⟩
  have h1 := hZ i0
  have h2 : (m₀ : ℝ) ≤ idx i0 := by exact_mod_cast hm i0
  rw [div_lt_div_iff_of_pos_right hn'] at h1
  linarith

theorem capN_zero_le_one (N : ℕ) : capN N 0 ≤ 1 := by
  unfold capN
  simp only [Real.rpow_zero, Nat.floor_one]
  rcases Nat.lt_or_ge N 2 with h | h
  · interval_cases N <;> simp
  · have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    rw [div_le_one hl]
    push_cast
    exact Real.log_le_log (by norm_num) (by exact_mod_cast h)

theorem card_SpG_le (n m₀ : ℕ) (Z cap : ℝ) {j : ℕ} (hj : j ≤ n) (hn : 1 ≤ n) :
    (SpG n m₀ Z cap j).card ≤ n ^ n := by
  refine (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans ?_)
  rw [idxSet, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_right hn hj

theorem card_SmG_le (n m₀ : ℕ) (Z cap : ℝ) {j : ℕ} (hj : j ≤ n) (hn : 1 ≤ n) :
    (SmG n m₀ Z cap j).card ≤ n ^ n := by
  refine (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans ?_)
  rw [idxSet, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_right hn hj

/-- Mark tuples of a box inside a set of strictly decreasing vectors are injective. -/
theorem markTuple_inj {r N : ℕ} (hN : 1 < N) {S : Set (Fin r → ℝ)} (hS : ∀ t ∈ S, StrictAnti t)
    {B : EBox r} (hB : B.set ⊆ S) {ℓ : Fin r → ℕ} (hℓ : ℓ ∈ B.tuples N) :
    Function.Injective ℓ :=
  (strictAnti_of_expVec hN (hS _ (hB (Finset.mem_filter.mp hℓ).2))).injective

end Goldbach1745928.V7.Transfer
