import MathlibNt.AnalyticNumberTheory.LargeSieve.FixedPrimitiveSquareMean
import Goldbach1745928.V7.Lichtman.Prop52Statement

/-!
# BDH helpers: large conductors via the primitive large sieve

`∑_{D < t ≤ Q} φ(t)⁻¹ ∑_{ψ prim mod t} |∑_{n ∼ N} f_n ψ(n)|² ≤ C (Q + #I/D) ∑ |f_n|²`,
transported from `chen1973Lemma2_equationThree_complex_fixed` (integer intervals) to `dyadic N`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real AnalyticNumberTheory.LargeSieve

/-- Transport of a sum over `Ioc a b ⊆ ℕ` to the integer interval `Icc (a+1) (a+(b-a))`. -/
lemma bdh_sum_Ioc_eq_Icc_int {M : Type*} [AddCommMonoid M] (a b : ℕ) (g : ℕ → M) :
    ∑ n ∈ Ioc a b, g n =
      ∑ m ∈ Icc ((a : ℤ) + 1) ((a : ℤ) + ((b - a : ℕ) : ℤ)), g m.toNat := by
  refine Finset.sum_nbij' (fun n => (n : ℤ)) (fun m => m.toNat) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
    omega
  · intro m hm
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢
    omega
  · intro n _; simp
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    omega
  · intro n _; simp

/-- The constant of the primitive large sieve. -/
noncomputable def bdhLSConst : ℝ := chen1973Lemma6Eq19SharpConstant

lemma bdhLSConst_pos : 0 < bdhLSConst := chen1973Lemma6_eq19SharpConstant_pos

/-- The primitive large sieve over conductors in `(D, Q]`, on a dyadic interval. -/
theorem bdh_large (N : ℝ) (f : ℕ → ℂ) (D Q : ℕ) (hD : 0 < D) :
    ∑ t ∈ Ioc D Q, (1 / (t.totient : ℝ)) * ∑ ψ : PrimitiveCharacter t,
        ‖∑ n ∈ dyadic N, f n * ψ.1 n‖ ^ 2 ≤
      bdhLSConst * ((Q : ℝ) + ((dyadic N).card : ℝ) / D) * ∑ n ∈ dyadic N, ‖f n‖ ^ 2 := by
  have h := chen1973Lemma2_equationThree_complex_fixed (fun m : ℤ => f m.toNat)
    (⌊N⌋₊ : ℤ) (⌊2 * N⌋₊ - ⌊N⌋₊) D Q hD
  have hcard : (dyadic N).card = ⌊2 * N⌋₊ - ⌊N⌋₊ := by simp [dyadic]
  unfold dyadic at hcard ⊢
  rw [hcard, bdh_sum_Ioc_eq_Icc_int _ _ (fun n => ‖f n‖ ^ 2), bdhLSConst]
  convert h using 3
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [bdh_sum_Ioc_eq_Icc_int _ _ (fun n => f n * ψ.1 n)]
  congr 2
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finset.mem_Icc] at hm
  have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
  congr 1
  rw [← Int.cast_natCast, this]

end Goldbach1745928.V7.Lichtman
