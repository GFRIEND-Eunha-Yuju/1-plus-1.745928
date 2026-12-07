import Goldbach1745928.V7.Spectral.Exceptional95

/-!
# Lichtman Theorem 9.5 for `N ≥ 1/2`: basic lemmas (adapted from spec2)

spec2's chain for Lichtman Theorem 9.5 (`Exceptional9*.lean`, `ExceptionalAvg.lean`,
`ExceptionalFcBound.lean`, `ExceptionalSigma.lean`) assumes `1 ≤ N`.  For `1/2 ≤ N < 1` one has
`⌊N⌋ = 0`, `⌊2N⌋ = 1`, so the only indicator is `1_{\{1\}}`.  This file restates the elementary
lemmas of that chain for `1/2 ≤ N`; the proofs are spec2's, with the `N < 1` case added.
-/

noncomputable section

open Complex Finset ComplexConjugate
open scoped Classical

namespace Goldbach1745928.V7.Spectral

lemma e1_floor_two {N : ℝ} (hN0 : 0 ≤ N) (hN1 : N < 1) : ⌊2 * N⌋₊ ≤ 1 := by
  have : ⌊2 * N⌋₊ < 2 := (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
  omega

lemma e1_floor_zero {N : ℝ} (hN1 : N < 1) : ⌊N⌋₊ = 0 := Nat.floor_eq_zero.mpr hN1

/-- spec2's `l2_indC` for `1/2 ≤ N`. -/
lemma e1_l2_indC {N : ℝ} (hN : 1 / 2 ≤ N) {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊) :
    ∑ n ∈ dyadic N, ‖indC ⌊N⌋₊ N1 n‖ ^ 2 ≤ 2 * N := by
  rcases le_or_gt 1 N with h | h
  · exact l2_indC h h2
  have hb : ∀ n ∈ dyadic N, ‖indC ⌊N⌋₊ N1 n‖ ^ 2 ≤ 1 := fun n _ => by
    unfold indC; split_ifs <;> simp
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold dyadic
  rw [Nat.card_Ioc]
  have := e1_floor_two (by linarith) h
  have : ((⌊2 * N⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : ⌊2 * N⌋₊ - ⌊N⌋₊ ≤ 1)
  linarith

lemma e1_l2_indC' {N : ℝ} (hN : 1 / 2 ≤ N) {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊) :
    0 ≤ ∑ n ∈ dyadic N, ‖indC ⌊N⌋₊ N1 n‖ ^ 2 ∧ ∑ n ∈ dyadic N, ‖indC ⌊N⌋₊ N1 n‖ ^ 2 ≤ 2 * N :=
  ⟨by positivity, e1_l2_indC hN h2⟩

lemma e1_l2_twc {N : ℝ} (hN : 1 / 2 ≤ N) {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊) (τ : ℝ) :
    ∑ n ∈ dyadic N, ‖twc N N1 τ n‖ ^ 2 ≤ 2 * N := by
  refine le_trans (le_of_eq ?_) (e1_l2_indC hN h2)
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold twc; rw [norm_mul, norm_phase, mul_one]

/-- spec2's `inv_sum_le_two` for `1/2 ≤ N`. -/
lemma e1_inv_sum_le_two {N : ℝ} (hN : 1 / 2 ≤ N) {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊) :
    ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), (1 / (i : ℝ)) ≤ 2 := by
  rcases le_or_gt 1 N with h | h
  · exact inv_sum_le_two h h2
  have := e1_floor_two (by linarith) h
  rw [Finset.Ioc_eq_empty_of_le (by omega)]
  simp

/-- spec2's `excS_partial` (Lichtman (9.23)) for `1/2 ≤ N`, partial summation: twisting `1_{(N,N₁]}` by `n^{iτ}` costs
`2 + 8τ²`. -/
theorem e1_excS_partial {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D)
    {Q Y N : ℝ} (hQ : 0 ≤ Q) (hY : 1 ≤ Y) (hN : 1 / 2 ≤ N) (τ : ℝ) {N1 : ℕ}
    (h1 : ⌊N⌋₊ < N1) (h2 : N1 ≤ ⌊2 * N⌋₊) {B : ℝ}
    (hB : ∀ n : ℕ, ⌊N⌋₊ < n → n ≤ N1 → excS D Q Y N (indC ⌊N⌋₊ n) ≤ B) :
    excS D Q Y N (fun k => if ⌊N⌋₊ < k ∧ k ≤ N1 then ((k : ℕ) : ℂ) ^ ((τ : ℂ) * I) else 0) ≤
      (2 + 8 * τ ^ 2) * B := by
  have hN2 : (1 : ℝ) / 2 ≤ N := hN
  set S1 := ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), (1 / (i : ℝ))
  have hS1 : S1 ≤ 2 := e1_inv_sum_le_two hN h2
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun i _ => by positivity
  have hB0 : 0 ≤ B := (excS_nonneg D Q (by linarith) N _).trans (hB N1 h1 le_rfl)
  have hlev : ∀ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊,
      ∑' j, excTerm (D q) Y N
        (fun k => if ⌊N⌋₊ < k ∧ k ≤ N1 then ((k : ℕ) : ℂ) ^ ((τ : ℂ) * I) else 0) j ≤
      2 * ∑' j, excTerm (D q) Y N (indC ⌊N⌋₊ N1) j +
        ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), 2 * τ ^ 2 * S1 *
          (1 / (i : ℝ) * ∑' j, excTerm (D q) Y N (indC ⌊N⌋₊ i) j) := by
    intro q hq
    obtain ⟨hq1, -⟩ := mem_levels hQ hq
    have sm := fun b => excTerm_summable hKS hM hq1 hY N hN2 b
    have sR : Summable fun j => 2 * excTerm (D q) Y N (indC ⌊N⌋₊ N1) j +
        ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), 2 * τ ^ 2 * S1 *
          (1 / (i : ℝ) * excTerm (D q) Y N (indC ⌊N⌋₊ i) j) :=
      ((sm _).mul_left 2).add (summable_sum fun i _ => ((sm _).mul_left _).mul_left _)
    refine ((sm _).tsum_le_tsum (fun j => excTerm_twist_le (D q) (by linarith) (by linarith)
      τ h1 h2 j) sR).trans (le_of_eq ?_)
    rw [((sm _).mul_left 2).tsum_add (summable_sum fun i _ => ((sm _).mul_left _).mul_left _),
      Summable.tsum_finsetSum fun i _ => ((sm _).mul_left _).mul_left _, tsum_mul_left]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tsum_mul_left, tsum_mul_left]
  unfold excS
  refine (Finset.sum_le_sum hlev).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hN1 := hB N1 h1 le_rfl
  have hX : ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), 1 / (i : ℝ) *
      ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ∑' j, excTerm (D q) Y N (indC ⌊N⌋₊ i) j ≤ S1 * B := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 := (Finset.mem_Ioc.mp hi)
    have := hB i hi1.1 (by omega)
    unfold excS at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  unfold excS at hN1
  have hτ : 0 ≤ 2 * τ ^ 2 * S1 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hX hτ
  have : 2 * τ ^ 2 * S1 * (S1 * B) ≤ 8 * τ ^ 2 * B := by
    have h4 : S1 * S1 ≤ 4 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (mul_nonneg (sq_nonneg τ) hB0)
    nlinarith
  linarith


/-- spec2's `bnd_from_blocks` for `1/2 ≤ N` from bounds on three untwisted blocks. -/
theorem e1_bnd_from_blocks {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D)
    {P Y N : ℝ} (hP : 0 ≤ P) (hY : 1 ≤ Y) (hN : 1 / 2 ≤ N) {N1 : ℕ} (h1 : ⌊N⌋₊ < N1)
    (h2 : N1 ≤ ⌊2 * N⌋₊) (S : Finset ℕ) (hS : ∀ c ∈ S, P < c ∧ (c : ℝ) ≤ 4096 * P)
    {B0 B1 B2 : ℝ}
    (hB0 : ∀ n : ℕ, ⌊N⌋₊ < n → n ≤ N1 → excS D P Y N (indC ⌊N⌋₊ n) ≤ B0)
    (hB1 : ∀ n : ℕ, ⌊N⌋₊ < n → n ≤ N1 → excS D (16 * P) Y N (indC ⌊N⌋₊ n) ≤ B1)
    (hB2 : ∀ n : ℕ, ⌊N⌋₊ < n → n ≤ N1 → excS D (256 * P) Y N (indC ⌊N⌋₊ n) ≤ B2) :
    ∀ τ : ℝ, ∑ c ∈ S, ∑' j, excTerm (D c) Y N (twc N N1 τ) j ≤
      (1 + τ ^ 2) * (8 * (B0 + B1 + B2)) := by
  intro τ
  have hb := sum_blocks hP S hS (fun c => ∑' j, excTerm (D c) Y N (twc N N1 τ) j)
    (fun c => tsum_nonneg fun j => excTerm_nonneg _ (by linarith) N _ j)
  have e : ∀ Q' : ℝ, ∑ c ∈ Ioc ⌊Q'⌋₊ ⌊16 * Q'⌋₊, ∑' j, excTerm (D c) Y N (twc N N1 τ) j =
      excS D Q' Y N (twc N N1 τ) := fun Q' => rfl
  rw [e, e, show (16 : ℝ) * (256 * P) = 16 * (256 * P) from rfl, e] at hb
  rw [twc_eq_cpow] at hb
  have p0 := e1_excS_partial hKS hM hP hY hN τ h1 h2 hB0
  have p1 := e1_excS_partial hKS hM (by linarith) hY hN τ h1 h2 hB1
  have p2 := e1_excS_partial hKS hM (by linarith) hY hN τ h1 h2 hB2
  have n0 := (excS_nonneg D P (by linarith) N _).trans (hB0 N1 h1 le_rfl)
  have n1 := (excS_nonneg D (16 * P) (by linarith) N _).trans (hB1 N1 h1 le_rfl)
  have n2 := (excS_nonneg D (256 * P) (by linarith) N _).trans (hB2 N1 h1 le_rfl)
  rw [twc_eq_cpow]
  have ht : 0 ≤ τ ^ 2 := sq_nonneg τ
  nlinarith

end Goldbach1745928.V7.Spectral
