import Goldbach1745928.V7.Transfer.LowerFLBox
import MathlibNt.SieveTheory.LinearSieve.UpperRosserDensity

/-!
# Upper certificate (A), pointwise layer: upper small-prime weights

* `upperMoebius_divSum_ge`: `∑_{e ∣ m} λ⁺(e) ≥ 1[(m,P)=1]` for an upper-Möbius weight
  supported on `P.divisors`.
* `divSum_piece_ge`: for a unit-coefficient piece whose cell products are coprime to `P`,
  `∑_{d ∣ n} (γ * λ⁺)(d) ≥ 1[(n,P)=1] · #{ℓ : ∏ℓ ∣ n}`.
* `flSmallU`: the upper Rosser weight of `flP N ξ` at level `D`.
-/

open Finset ArithmeticFunction
open scoped Classical
open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace Goldbach1745928.V7.Transfer

theorem upperMoebius_divSum_ge {P : ℕ} {lam : ℕ → ℝ}
    (hcert : MathlibNt.SieveTheory.LinearSieve.IsUpperMoebiusOn P lam)
    (hsupp : ∀ e, lam e ≠ 0 → e ∣ P) {m : ℕ} (hm : m ≠ 0) :
    (if m.Coprime P then 1 else 0) ≤ divSum lam m := by
  have hsplit : divSum lam m = ∑ e ∈ (m.gcd P).divisors, lam e := by
    rw [divSum]
    have hsub : (m.gcd P).divisors ⊆ m.divisors :=
      Nat.divisors_subset_of_dvd hm (Nat.gcd_dvd_left m P)
    refine (Finset.sum_subset hsub fun e he hne => ?_).symm
    by_contra hl
    have heP := hsupp e hl
    have hem := Nat.dvd_of_mem_divisors he
    exact hne (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hem heP,
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm)).ne'⟩)
  rw [hsplit]
  exact hcert _ (Nat.gcd_dvd_right m P)

/-- **Pointwise upper bound for one piece.** -/
theorem divSum_piece_ge {N P : ℕ} {Pc : Piece} (hcoef : Pc.coef = 1)
    (hcert : MathlibNt.SieveTheory.LinearSieve.IsUpperMoebiusOn P Pc.small)
    (hsupp : ∀ e, Pc.small e ≠ 0 → e ∣ P)
    (hcop : ∀ q, cellCount N Pc.cells q ≠ 0 → q.Coprime P) {n : ℕ} (hn : n ≠ 0) :
    (if n.Coprime P then 1 else 0) *
      (((cellTuples N Pc.cells).filter fun ℓ => (∏ v, ℓ v) ∣ n).card : ℝ) ≤
      divSum (Pc.coeff N) n := by
  set A := toArith (cellCount N Pc.cells)
  set B := toArith Pc.small
  have hc : ∀ d, d ≠ 0 → Pc.coeff N d = (A * B) d := by
    intro d hd
    rw [toArith_mul_apply _ _ hd, Piece.coeff, hcoef, one_mul]
  have h1 : divSum (Pc.coeff N) n = divSum (fun d => (A * B) d) n := by
    unfold divSum
    exact Finset.sum_congr rfl fun d hd => hc d (Nat.pos_of_mem_divisors hd).ne'
  have h2 : toArith (fun d => (A * B) d) = A * B := by
    ext d; by_cases hd : d = 0
    · simp [hd]
    · rw [toArith_apply hd]
  rw [h1, divSum_eq_zeta, h2, mul_assoc, mul_apply, ← sum_cellCount_divisors N _ hn,
    Finset.mul_sum, ← Nat.sum_divisorsAntidiagonal (f := fun q _ => _)]
  refine Finset.sum_le_sum fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have hx1 : x.1 ≠ 0 := fun h0 => hn (by rw [← hx'.1, h0, zero_mul])
  have hx2 : x.2 ≠ 0 := fun h0 => hn (by rw [← hx'.1, h0, mul_zero])
  rw [toArith_apply hx1, ← divSum_eq_zeta]
  by_cases hq : cellCount N Pc.cells x.1 = 0
  · simp [hq]
  have hqP := hcop _ hq
  have hb := upperMoebius_divSum_ge hcert hsupp hx2
  have hiff : x.2.Coprime P ↔ n.Coprime P := by
    rw [← hx'.1, Nat.coprime_mul_iff_left]; exact ⟨fun h => ⟨hqP, h⟩, fun h => h.2⟩
  rw [mul_comm (ite _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (cellCount_nonneg _ _ _)
  simpa only [hiff] using hb

/-- The FL upper small weight: the upper Rosser weight of `flP` at level `D`. -/
noncomputable def flSmallU (N : ℕ) (ξ : ℝ) (D : ℕ) : ℕ → ℝ :=
  MathlibNt.SieveTheory.LinearSieve.upperRosserWeight (flP N ξ) D

theorem flSmallU_supp {N : ℕ} {ξ : ℝ} {D e : ℕ} (h : flSmallU N ξ D e ≠ 0) :
    e ∣ flP N ξ ∧ e < D := by
  unfold flSmallU MathlibNt.SieveTheory.LinearSieve.upperRosserWeight at h
  split_ifs at h with hc
  · exact ⟨Nat.dvd_of_mem_divisors hc.1, hc.2.1⟩
  · exact ⟨Nat.dvd_of_mem_divisors hc.1, hc.2.1⟩
  · exact absurd rfl h

theorem flSmallU_cert {N : ℕ} {ξ : ℝ} {D : ℕ} (hD1 : 1 < D)
    (hD : ∀ p ∈ (flP N ξ).primeFactors, p < D) :
    MathlibNt.SieveTheory.LinearSieve.IsUpperMoebiusOn (flP N ξ) (flSmallU N ξ D) :=
  MathlibNt.SieveTheory.LinearSieve.upperRosserWeight_certificate
    (goldbachS1ProdPrimes_squarefree _ _) (goldbachS1ProdPrimes_ne_zero _ _) hD1 hD

theorem abs_flSmallU_le_one (N : ℕ) (ξ : ℝ) (D e : ℕ) : |flSmallU N ξ D e| ≤ 1 := by
  unfold flSmallU MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
  split_ifs <;> norm_num

end Goldbach1745928.V7.Transfer
