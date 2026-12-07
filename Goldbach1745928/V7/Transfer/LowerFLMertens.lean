import MathlibNt.SieveTheory.LiLiuGoldbachB10SieveProduct
import MathlibNt.SieveTheory.LiLiuGoldbachS1Carrier
import Goldbach1745928.Normalization

/-!
# Mertens lower bound for the Goldbach sieve product at `z ≥ N^{1/A}`

A copy of goldbach-lean's `goldbachS1PrimeProduct_log_ge_liuSingularSeries`
(`LiLiuGoldbachS1SieveProductLower.lean`, stated there for `A = 18`) with the
exponent `18` replaced by an arbitrary `A ≥ 1`: at most `A` odd prime divisors of
`N` lie above `z`.  `sieveProduct_S1_lower` is the form consumed by the
fundamental-lemma certificate: `V(N^ξ) ξ log N ≥ 2e^{-γ}(1-η) C(N)`.
-/

noncomputable section

open scoped BigOperators
open Classical

namespace Goldbach1745928.V7.Transfer.FLMertens
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

variable {A : ℕ}

private def FLMertensOmittedPrimes (N Z : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun p => 2 < p ∧ Z ≤ p)

private noncomputable def FLMertensOmittedCorrection (N Z : ℕ) : ℝ :=
  (FLMertensOmittedPrimes N Z).prod SingularSeries.liuCorrectionFactor

private theorem FLMertens_log_lower_of_two_mul_exp_le
    {A : ℝ} {Z : ℕ} (hZ : 2 ≤ Z)
    (hZA : 2 * Real.exp A ≤ (Z : ℝ)) :
    A ≤ Real.log ((Z - 1 : ℕ) : ℝ) := by
  have hExp : Real.exp A ≤ ((Z - 1 : ℕ) : ℝ) := by
    have hmid : Real.exp A ≤ (Z : ℝ) / 2 := by
      linarith only [hZA]
    have hhalf : (Z : ℝ) / 2 ≤ ((Z - 1 : ℕ) : ℝ) := by
      have hnat : Z ≤ 2 * (Z - 1) := by omega
      have hcast : (Z : ℝ) ≤ 2 * ((Z - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith only [hcast]
    exact hmid.trans hhalf
  have hlog := Real.log_le_log (Real.exp_pos A) hExp
  simpa [Real.log_exp] using hlog

private theorem FLMertens_absConst_div_log_le
    {δ C : ℝ} (hδ : 0 < δ) {Z : ℕ} (hZ : 3 ≤ Z)
    (hZA :
      2 * Real.exp (|C| / (δ * Real.exp (-Real.eulerMascheroniConstant))) ≤ (Z : ℝ)) :
    |C| / Real.log ((Z - 1 : ℕ) : ℝ) ≤
      δ * Real.exp (-Real.eulerMascheroniConstant) := by
  have hlogPos : 0 < Real.log ((Z - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Z - 1 by omega))
  exact (div_le_comm₀ hlogPos (mul_pos hδ (Real.exp_pos _))).2
    (FLMertens_log_lower_of_two_mul_exp_le (by omega) hZA)

private theorem FLMertens_liuCorrectionTruncated_eq_smallFactors
    {N Z : ℕ} (hN : 0 < N) (hZ : 1 ≤ Z) :
    SingularSeries.liuCorrectionTruncated N (Z - 1) =
      (N.primeFactors.filter (fun p => 2 < p ∧ p < Z)).prod
        SingularSeries.liuCorrectionFactor := by
  classical
  unfold SingularSeries.liuCorrectionTruncated
  rw [Nat.sub_add_cancel hZ, ← Finset.prod_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range,
    Nat.mem_primeFactors_of_ne_zero hN.ne']
  tauto

private theorem FLMertens_liuCorrection_eq_truncated_mul_omitted
    {N Z : ℕ} (hN : 0 < N) (hZ : 1 ≤ Z) :
    SingularSeries.liuCorrection N =
      SingularSeries.liuCorrectionTruncated N (Z - 1) *
        FLMertensOmittedCorrection N Z := by
  classical
  rw [FLMertens_liuCorrectionTruncated_eq_smallFactors hN hZ,
    SingularSeries.liuCorrection, FLMertensOmittedCorrection]
  simpa only [Finset.filter_filter, not_lt, FLMertensOmittedPrimes] using
    (Finset.prod_filter_mul_prod_filter_not
      (N.primeFactors.filter fun p => 2 < p)
      (fun p => p < Z) SingularSeries.liuCorrectionFactor).symm

private theorem FLMertens_omittedPrimeProduct_dvd
    (N Z : ℕ) :
    (FLMertensOmittedPrimes N Z).prod id ∣ N := by
  have hsubset : FLMertensOmittedPrimes N Z ⊆ N.primeFactors :=
    Finset.filter_subset _ _
  exact (Finset.prod_dvd_prod_of_subset _ _ id hsubset).trans
    (Nat.prod_primeFactors_dvd N)

private theorem FLMertens_pow_card_le_omittedPrimeProduct
    (N Z : ℕ) :
    Z ^ (FLMertensOmittedPrimes N Z).card ≤
      (FLMertensOmittedPrimes N Z).prod id := by
  exact Finset.pow_card_le_prod _ id Z
    (fun p hp => (Finset.mem_filter.mp hp).2.2)

private theorem FLMertens_omittedPrimeCard_le_A
    {N Z : ℕ} (hN : 0 < N) (hZ : 2 ≤ Z) (hNZ : N ≤ Z ^ A) :
    (FLMertensOmittedPrimes N Z).card ≤ A := by
  apply (pow_le_pow_iff_right₀ (show 1 < Z by omega)).mp
  exact (FLMertens_pow_card_le_omittedPrimeProduct N Z).trans
    ((Nat.le_of_dvd hN (FLMertens_omittedPrimeProduct_dvd N Z)).trans hNZ)

private theorem FLMertens_correctionFactor_le_exp
    {p Z : ℕ} (hp2 : 2 < p) (hZ : 3 ≤ Z) (hZp : Z ≤ p) :
    SingularSeries.liuCorrectionFactor p ≤
      Real.exp (1 / ((Z - 2 : ℕ) : ℝ)) := by
  have hp2R : (2 : ℝ) < p := by exact_mod_cast hp2
  have hp2' : 0 < (p : ℝ) - 2 := sub_pos.mpr hp2R
  have hZ2 : 2 ≤ Z := by omega
  have hZ2' : 0 < ((Z - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Z - 2 by omega)
  have hden :
      ((Z - 2 : ℕ) : ℝ) ≤ (p : ℝ) - 2 := by
    have hcast : ((Z - 2 : ℕ) : ℝ) = (Z : ℝ) - 2 := by
      simpa using (Nat.cast_sub hZ2 : ((Z - 2 : ℕ) : ℝ) = (Z : ℝ) - (2 : ℝ))
    have hpCast : (Z : ℝ) ≤ p := by exact_mod_cast hZp
    rw [hcast]
    exact sub_le_sub_right hpCast 2
  have hrecip :
      1 / ((p : ℝ) - 2) ≤ 1 / ((Z - 2 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hZ2' hden
  have hfactor :
      SingularSeries.liuCorrectionFactor p = 1 + 1 / ((p : ℝ) - 2) := by
    unfold SingularSeries.liuCorrectionFactor
    have hp2ne : (p : ℝ) - 2 ≠ 0 := hp2'.ne'
    field_simp [hp2ne]
    ring
  calc
    SingularSeries.liuCorrectionFactor p = 1 + 1 / ((p : ℝ) - 2) := hfactor
    _ ≤ Real.exp (1 / ((p : ℝ) - 2)) := by
          simpa [add_comm] using Real.add_one_le_exp (1 / ((p : ℝ) - 2))
    _ ≤ Real.exp (1 / ((Z - 2 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hrecip

private theorem FLMertens_omittedCorrection_le_exp
    {N Z : ℕ} (hZ : 3 ≤ Z) :
    FLMertensOmittedCorrection N Z ≤
      Real.exp (((FLMertensOmittedPrimes N Z).card : ℝ) / ((Z - 2 : ℕ) : ℝ)) := by
  classical
  calc
    FLMertensOmittedCorrection N Z ≤
        (FLMertensOmittedPrimes N Z).prod
          (fun _ => Real.exp (1 / ((Z - 2 : ℕ) : ℝ))) := by
      unfold FLMertensOmittedCorrection
      apply Finset.prod_le_prod
      · intro p hp
        exact (SingularSeries.liuCorrectionFactor_pos (Finset.mem_filter.mp hp).2.1).le
      · intro p hp
        exact FLMertens_correctionFactor_le_exp
          (Finset.mem_filter.mp hp).2.1 hZ (Finset.mem_filter.mp hp).2.2
    _ = Real.exp
        (∑ _p ∈ FLMertensOmittedPrimes N Z, (1 / ((Z - 2 : ℕ) : ℝ) : ℝ)) := by
          rw [Real.exp_sum]
    _ = Real.exp (((FLMertensOmittedPrimes N Z).card : ℝ) /
          ((Z - 2 : ℕ) : ℝ)) := by
          simp [div_eq_mul_inv]

private theorem FLMertens_exp_A_div_le_one_add
    {δ : ℝ} (hδ : 0 < δ) {Z : ℕ}
    (hZ : 3 + (A : ℝ) / Real.log (1 + δ) ≤ (Z : ℝ)) :
    Real.exp ((A : ℝ) / ((Z - 2 : ℕ) : ℝ)) ≤ 1 + δ := by
  have hlogPos : 0 < Real.log (1 + δ) := by
    apply Real.log_pos
    linarith
  have htailNonneg : 0 ≤ (A : ℝ) / Real.log (1 + δ) := by positivity
  have hZ3 : (3 : ℝ) ≤ Z := (le_add_of_nonneg_right htailNonneg).trans hZ
  have hZ3Nat : 3 ≤ Z := by exact_mod_cast hZ3
  have hZ2 : 2 ≤ Z := by omega
  have hZ2Pos : 0 < ((Z - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Z - 2 by omega)
  have hcast : ((Z - 2 : ℕ) : ℝ) = (Z : ℝ) - 2 := by
    simpa using (Nat.cast_sub hZ2 : ((Z - 2 : ℕ) : ℝ) = (Z : ℝ) - (2 : ℝ))
  have hden :
      (A : ℝ) / Real.log (1 + δ) ≤ ((Z - 2 : ℕ) : ℝ) := by
    rw [hcast]
    linarith only [hZ]
  have hdiv : (A : ℝ) / ((Z - 2 : ℕ) : ℝ) ≤ Real.log (1 + δ) :=
    (div_le_comm₀ hZ2Pos hlogPos).2 hden
  calc
    Real.exp ((A : ℝ) / ((Z - 2 : ℕ) : ℝ)) ≤ Real.exp (Real.log (1 + δ)) :=
      Real.exp_le_exp.mpr hdiv
    _ = 1 + δ := by
      rw [Real.exp_log]
      linarith

private theorem FLMertens_omittedCorrection_le_one_add
    {N Z : ℕ} (hN : 0 < N) (hZ : 3 ≤ Z) (hNZ : N ≤ Z ^ A)
    {δ : ℝ} (hδ : 0 < δ)
    (hcut : 3 + (A : ℝ) / Real.log (1 + δ) ≤ (Z : ℝ)) :
    FLMertensOmittedCorrection N Z ≤ 1 + δ := by
  have hcard :
      (FLMertensOmittedPrimes N Z).card ≤ A :=
    FLMertens_omittedPrimeCard_le_A hN (by omega) hNZ
  have hdenPos : 0 < ((Z - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Z - 2 by omega)
  have hdiv :
      (((FLMertensOmittedPrimes N Z).card : ℝ) / ((Z - 2 : ℕ) : ℝ)) ≤
        (A : ℝ) / ((Z - 2 : ℕ) : ℝ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hdenPos.le
  calc
    FLMertensOmittedCorrection N Z ≤
        Real.exp (((FLMertensOmittedPrimes N Z).card : ℝ) /
          ((Z - 2 : ℕ) : ℝ)) :=
      FLMertens_omittedCorrection_le_exp hZ
    _ ≤ Real.exp ((A : ℝ) / ((Z - 2 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hdiv
    _ ≤ 1 + δ := FLMertens_exp_A_div_le_one_add hδ hcut

private theorem FLMertens_correctionTruncated_ge_one_sub
    {N Z : ℕ} (hN : 0 < N) (hZ : 3 ≤ Z) (hNZ : N ≤ Z ^ A)
    {δ : ℝ} (hδ : 0 < δ)
    (hcut : 3 + (A : ℝ) / Real.log (1 + δ) ≤ (Z : ℝ)) :
    (1 - δ) * SingularSeries.liuCorrection N ≤
      SingularSeries.liuCorrectionTruncated N (Z - 1) := by
  let T := FLMertensOmittedCorrection N Z
  have hTpos : 0 < T := by
    unfold T FLMertensOmittedCorrection
    exact Finset.prod_pos fun p hp =>
      SingularSeries.liuCorrectionFactor_pos (Finset.mem_filter.mp hp).2.1
  have hTle : T ≤ 1 + δ :=
    FLMertens_omittedCorrection_le_one_add hN hZ hNZ hδ hcut
  have hInv₁ : 1 - δ ≤ (1 + δ)⁻¹ := by
    have h1δ : 0 < 1 + δ := by linarith
    have hmul : (1 - δ) * (1 + δ) ≤ 1 := by
      nlinarith only [sq_nonneg δ]
    simpa [one_div] using (le_div_iff₀ h1δ).2 hmul
  have hInv₂ : (1 + δ)⁻¹ ≤ T⁻¹ := by
    have h1δ : 0 < 1 + δ := by linarith
    exact (inv_le_inv₀ h1δ hTpos).2 hTle
  have hInv : 1 - δ ≤ T⁻¹ := hInv₁.trans hInv₂
  have hCorrNonneg : 0 ≤ SingularSeries.liuCorrection N := (SingularSeries.liuCorrection_pos N).le
  have hmul :
      (1 - δ) * SingularSeries.liuCorrection N ≤
        SingularSeries.liuCorrection N * T⁻¹ := by
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right hInv hCorrNonneg
  have hdecomp :
      SingularSeries.liuCorrection N =
        SingularSeries.liuCorrectionTruncated N (Z - 1) * T := by
    simpa [T] using
      FLMertens_liuCorrection_eq_truncated_mul_omitted hN (by omega)
  have hrewrite :
      SingularSeries.liuCorrection N * T⁻¹ =
        SingularSeries.liuCorrectionTruncated N (Z - 1) := by
    rw [hdecomp]
    field_simp [hTpos.ne']
  calc
    (1 - δ) * SingularSeries.liuCorrection N ≤
        SingularSeries.liuCorrection N * T⁻¹ := hmul
    _ = SingularSeries.liuCorrectionTruncated N (Z - 1) := hrewrite

private theorem FLMertens_truncated_ge_one_sub_liuSingularSeries
    {N Z : ℕ} (hN : 0 < N) (hZ : 3 ≤ Z) (hNZ : N ≤ Z ^ A)
    {δ : ℝ} (hδ : 0 < δ)
    (hcut : 3 + (A : ℝ) / Real.log (1 + δ) ≤ (Z : ℝ)) :
    (1 - δ) * SingularSeries.liuSingularSeries N ≤
      SingularSeries.liuSingularSeriesTruncated N (Z - 1) := by
  have hCorr :
      (1 - δ) * SingularSeries.liuCorrection N ≤
        SingularSeries.liuCorrectionTruncated N (Z - 1) :=
    FLMertens_correctionTruncated_ge_one_sub hN hZ hNZ hδ hcut
  calc
    (1 - δ) * SingularSeries.liuSingularSeries N =
        ((1 - δ) * SingularSeries.liuCorrection N) * SingularSeries.liuUniversalProduct := by
          rw [SingularSeries.liuSingularSeries]
          ring
    _ ≤ SingularSeries.liuCorrectionTruncated N (Z - 1) *
          SingularSeries.liuUniversalProduct := by
          exact mul_le_mul_of_nonneg_right hCorr SingularSeries.liuUniversalProduct_nonneg
    _ ≤ SingularSeries.liuCorrectionTruncated N (Z - 1) *
          SingularSeries.liuUniversalProductTruncated (Z - 1) := by
          exact mul_le_mul_of_nonneg_left
            (SingularSeries.liuUniversalProduct_le_truncated (Z - 1))
            (SingularSeries.liuCorrectionTruncated_pos N (Z - 1)).le
    _ = SingularSeries.liuSingularSeriesTruncated N (Z - 1) := by
          rw [SingularSeries.liuSingularSeriesTruncated_factorization]

private theorem FLMertens_nat_le_ceil_pow
    (hA : 0 < A) {N : ℕ} {z : ℝ} (hz : (N : ℝ) ^ (1 / (A : ℝ)) ≤ z) :
    N ≤ Nat.ceil z ^ A := by
  have hceil : (N : ℝ) ^ (1 / (A : ℝ)) ≤ (Nat.ceil z : ℝ) := hz.trans (Nat.le_ceil z)
  have hpow :
      ((N : ℝ) ^ (1 / (A : ℝ))) ^ A ≤ (Nat.ceil z : ℝ) ^ A := by
    exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N) _) hceil A
  have hmain : (N : ℝ) ≤ (Nat.ceil z : ℝ) ^ A := by
    calc
      (N : ℝ) = ((N : ℝ) ^ (1 / (A : ℝ))) ^ A := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
        have : (A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
        field_simp
        simp
      _ ≤ (Nat.ceil z : ℝ) ^ A := hpow
  exact_mod_cast hmain

private theorem FLMertens_goldbachSieveProduct_nonneg
    {N Z : ℕ} (hEven : Even N) :
    0 ≤ MertensTheorem.goldbachSieveProduct N Z := by
  exact GoldbachLiuProductBridge.product_nonneg hEven

theorem goldbachPrimeProduct_log_ge_A (hA : 0 < A)
    (η : ℝ) (hη : 0 < η) (_hη1 : η < 1) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → ∀ z : ℝ,
      (N : ℝ) ^ (1 / (A : ℝ)) ≤ z →
        2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - η) *
            SingularSeries.liuSingularSeries N ≤
          MertensTheorem.goldbachSieveProduct N (Nat.ceil z) * Real.log z := by
  let δ : ℝ := η / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδlt1 : δ < 1 := by
    dsimp [δ]
    linarith only [_hη1]
  have hOneSubδ : 0 ≤ 1 - δ := sub_nonneg.mpr hδlt1.le
  obtain ⟨C, hC⟩ := GoldbachLiuProductBridge.exists_log_bounds
  let tailThreshold : ℝ := 3 + (A : ℝ) / Real.log (1 + δ)
  let errThreshold : ℝ :=
    2 * Real.exp (|C| / (δ * Real.exp (-Real.eulerMascheroniConstant)))
  let Z₀ : ℕ := Nat.ceil (max tailThreshold errThreshold)
  let N₀ : ℕ := max 4 (Z₀ ^ A)
  refine ⟨N₀, le_max_left _ _, ?_⟩
  intro N hNN₀ hEven z hz
  let Z : ℕ := Nat.ceil z
  have hN4 : 4 ≤ N := (le_max_left 4 (Z₀ ^ A)).trans hNN₀
  have hNpos : 0 < N := by omega
  have hZ₀Pow : Z₀ ^ A ≤ N := (le_max_right 4 (Z₀ ^ A)).trans hNN₀
  have hZ₀leRoot : (Z₀ : ℝ) ≤ (N : ℝ) ^ (1 / (A : ℝ)) := by
    have hcast : (Z₀ : ℝ) ^ A ≤ (N : ℝ) := by
      exact_mod_cast hZ₀Pow
    have hroot :=
      Real.rpow_le_rpow (by positivity : 0 ≤ (Z₀ : ℝ) ^ A) hcast
        (by norm_num : 0 ≤ (1 / (A : ℝ)))
    calc
      (Z₀ : ℝ) = ((Z₀ : ℝ) ^ A) ^ (1 / (A : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Z₀)]
        have : (A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
        rw [mul_one_div_cancel this, Real.rpow_one]
      _ ≤ (N : ℝ) ^ (1 / (A : ℝ)) := hroot
  have hZ₀lez : (Z₀ : ℝ) ≤ z := hZ₀leRoot.trans hz
  have hZ₀leZ : Z₀ ≤ Z := by
    dsimp [Z]
    exact_mod_cast (hZ₀lez.trans (Nat.le_ceil z))
  have hZ₀Cast : (Z₀ : ℝ) ≤ Z := by exact_mod_cast hZ₀leZ
  have hcut : max tailThreshold errThreshold ≤ (Z : ℝ) := by
    exact (Nat.le_ceil (max tailThreshold errThreshold)).trans hZ₀Cast
  have htailCut : tailThreshold ≤ (Z : ℝ) := (le_max_left _ _).trans hcut
  have herrCut : errThreshold ≤ (Z : ℝ) := (le_max_right _ _).trans hcut
  have hlogTailPos : 0 < Real.log (1 + δ) := by
    apply Real.log_pos
    linarith
  have htailNonneg : 0 ≤ (A : ℝ) / Real.log (1 + δ) := by positivity
  have hZ3r : (3 : ℝ) ≤ Z := by
    have htailCut' : 3 + (A : ℝ) / Real.log (1 + δ) ≤ (Z : ℝ) := by
      simpa [tailThreshold] using htailCut
    exact (le_add_of_nonneg_right htailNonneg).trans htailCut'
  have hZ3 : 3 ≤ Z := by exact_mod_cast hZ3r
  have hNZ : N ≤ Z ^ A := by
    dsimp [Z]
    exact FLMertens_nat_le_ceil_pow hA hz
  have htruncLower :
      (1 - δ) * SingularSeries.liuSingularSeries N ≤
        SingularSeries.liuSingularSeriesTruncated N (Z - 1) :=
    FLMertens_truncated_ge_one_sub_liuSingularSeries hNpos hZ3 hNZ hδ <|
      by simpa [tailThreshold] using htailCut
  have hErr :
      |C| / Real.log ((Z - 1 : ℕ) : ℝ) ≤
        δ * Real.exp (-Real.eulerMascheroniConstant) :=
    FLMertens_absConst_div_log_le hδ hZ3 <| by
      dsimp [errThreshold] at herrCut
      exact herrCut
  -- The exact finite product and the Mertens denominator are handled once
  -- in the shared bridge; the omitted divisor correction remains above.
  have hMulLog := (hC N Z hZ3 hEven hN4).1
  have hCoeffLower :
      Real.exp (-Real.eulerMascheroniConstant) * (1 - δ) ≤
        Real.exp (-Real.eulerMascheroniConstant) -
          |C| / Real.log ((Z - 1 : ℕ) : ℝ) := by
    linarith only [hErr]
  have hTruncNonneg :
      0 ≤ 2 * SingularSeries.liuSingularSeriesTruncated N (Z - 1) := by
    have hTruncPos : 0 < SingularSeries.liuSingularSeriesTruncated N (Z - 1) :=
      SingularSeries.liuSingularSeriesTruncated_pos N (Z - 1)
    positivity
  have hMainLower :
      2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - δ) *
          SingularSeries.liuSingularSeriesTruncated N (Z - 1) ≤
        MertensTheorem.goldbachSieveProduct N Z * Real.log ((Z - 1 : ℕ) : ℝ) := by
    calc
      2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - δ) *
          SingularSeries.liuSingularSeriesTruncated N (Z - 1)
        = 2 * SingularSeries.liuSingularSeriesTruncated N (Z - 1) *
            (Real.exp (-Real.eulerMascheroniConstant) * (1 - δ)) := by
              ring
      _ ≤ 2 * SingularSeries.liuSingularSeriesTruncated N (Z - 1) *
            (Real.exp (-Real.eulerMascheroniConstant) -
              |C| / Real.log ((Z - 1 : ℕ) : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hCoeffLower hTruncNonneg
      _ ≤ MertensTheorem.goldbachSieveProduct N Z * Real.log ((Z - 1 : ℕ) : ℝ) := hMulLog
  have hCoeffNonneg :
      0 ≤ 2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - δ) := by
    exact mul_nonneg (by positivity) hOneSubδ
  have hStrong :
      2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - δ) ^ 2 *
          SingularSeries.liuSingularSeries N ≤
        MertensTheorem.goldbachSieveProduct N Z * Real.log ((Z - 1 : ℕ) : ℝ) := by
    calc
      2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - δ) ^ 2 *
          SingularSeries.liuSingularSeries N
        = (2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - δ)) *
            ((1 - δ) * SingularSeries.liuSingularSeries N) := by
              ring
      _ ≤ (2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - δ)) *
            SingularSeries.liuSingularSeriesTruncated N (Z - 1) := by
              exact mul_le_mul_of_nonneg_left htruncLower hCoeffNonneg
      _ = 2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - δ) *
            SingularSeries.liuSingularSeriesTruncated N (Z - 1) := by
              ring
      _ ≤ MertensTheorem.goldbachSieveProduct N Z * Real.log ((Z - 1 : ℕ) : ℝ) := hMainLower
  have hEtaCoeff :
      1 - η ≤ (1 - δ) ^ 2 := by
    dsimp [δ]
    nlinarith only [sq_nonneg η]
  have hEtaToDelta :
      2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - η) *
          SingularSeries.liuSingularSeries N ≤
        2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - δ) ^ 2 *
          SingularSeries.liuSingularSeries N := by
    have hbase : 0 ≤ 2 * Real.exp (-Real.eulerMascheroniConstant) := by positivity
    have hcoef :
        2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - η) ≤
          2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - δ) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hEtaCoeff hbase
    exact mul_le_mul_of_nonneg_right hcoef (SingularSeries.liuSingularSeries_pos N).le
  have hVnonneg : 0 ≤ MertensTheorem.goldbachSieveProduct N Z :=
    FLMertens_goldbachSieveProduct_nonneg hEven
  have hargPos : 0 < ((Z - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Z - 1 by omega)
  have hargLt : ((Z - 1 : ℕ) : ℝ) < z := by
    have hzNonneg : 0 ≤ z := le_trans (Real.rpow_nonneg (Nat.cast_nonneg N) _) hz
    have hceilLt : (Z : ℝ) < z + 1 := by
      dsimp [Z]
      exact Nat.ceil_lt_add_one hzNonneg
    have hcast : ((Z - 1 : ℕ) : ℝ) = (Z : ℝ) - 1 := by
      simpa using (Nat.cast_sub (by omega : 1 ≤ Z) :
        ((Z - 1 : ℕ) : ℝ) = (Z : ℝ) - ((1 : ℕ) : ℝ))
    rw [hcast]
    linarith only [hceilLt]
  have hlogMono :
      Real.log ((Z - 1 : ℕ) : ℝ) ≤ Real.log z := by
    exact Real.log_le_log hargPos hargLt.le
  calc
    2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - η) *
        SingularSeries.liuSingularSeries N
      ≤ 2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - δ) ^ 2 *
          SingularSeries.liuSingularSeries N := hEtaToDelta
    _ ≤ MertensTheorem.goldbachSieveProduct N Z * Real.log ((Z - 1 : ℕ) : ℝ) := hStrong
    _ ≤ MertensTheorem.goldbachSieveProduct N Z * Real.log z := by
      exact mul_le_mul_of_nonneg_left hlogMono hVnonneg

theorem liuSingularSeries_eq_singularFactor (N : ℕ) :
    SingularSeries.liuSingularSeries N = Goldbach1745928.singularFactor N := by
  unfold SingularSeries.liuSingularSeries Goldbach1745928.singularFactor
  rw [mul_comm]
  congr 1
  · unfold SingularSeries.liuUniversalProduct Goldbach1745928.universalFactor
    congr 1; funext p
    unfold SingularSeries.liuBaseDeviation Goldbach1745928.primeDefect
    split_ifs <;> ring

theorem sieveProduct_S1_eq (N : ℕ) (hEven : Even N) (ε z : ℝ) :
    AnalyticNumberTheory.Sieve.sieveProductPrimeFactors (goldbachS1BoundingSieve N hEven ε z) =
      MertensTheorem.goldbachSieveProduct N (Nat.ceil z) := by
  unfold AnalyticNumberTheory.Sieve.sieveProductPrimeFactors MertensTheorem.goldbachSieveProduct
  show ∏ p ∈ (goldbachS1ProdPrimes N z).primeFactors, _ = _
  rw [goldbachS1ProdPrimes_primeFactors]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := (mem_goldbachS1SiftingPrimes_iff.mp hp).2.1
  show 1 - AnalyticNumberTheory.Sieve.goldbachNu p = _
  rw [AnalyticNumberTheory.Sieve.goldbachNu_apply_prime hp']

/-- `V_N(N^ξ) · ξ log N ≥ 2e^{-γ}(1-η) C(N)` for large even `N`. -/
theorem sieveProduct_S1_lower {ξ : ℝ} (hξ : 0 < ξ) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ hEven : Even N, ∀ ε : ℝ,
      2 * Real.exp (-Real.eulerMascheroniConstant) * (1 - η) * Goldbach1745928.singularFactor N ≤
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
            (goldbachS1BoundingSieve N hEven ε ((N : ℝ) ^ ξ)) * (ξ * Real.log N) := by
  obtain ⟨A, hA⟩ := exists_nat_gt (1 / ξ)
  have hA0 : 0 < A := by
    have : (0 : ℝ) < A := lt_trans (by positivity) hA
    exact_mod_cast this
  obtain ⟨N₀, hN4, hN⟩ := goldbachPrimeProduct_log_ge_A hA0 η hη hη1
  refine ⟨N₀, fun N hNN hEven ε => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hAξ : 1 / (A : ℝ) ≤ ξ := by
    rw [div_le_iff₀ (by exact_mod_cast hA0)]
    rw [div_lt_iff₀ hξ] at hA
    linarith
  have h := hN N hNN hEven ((N : ℝ) ^ ξ) (Real.rpow_le_rpow_of_exponent_le hN1 hAξ)
  rw [liuSingularSeries_eq_singularFactor, ← sieveProduct_S1_eq N hEven ε,
    Real.log_rpow (by linarith)] at h
  exact h

end Goldbach1745928.V7.Transfer.FLMertens