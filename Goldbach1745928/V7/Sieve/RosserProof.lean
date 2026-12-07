import Goldbach1745928.V7.Sieve.RosserEnvelope

/-!
# Proof of `RosserIwaniecUpper` and `RosserIwaniecLower`

From Suzuki's all-depth Lemma 14.4 / Lemma 14.7 in goldbach-lean (whose
moving domain is `s > 1` for odd depth and `s ≥ 2` for even depth, up to the
growing source cutoff `σ(D)`), the factor identification of `RosserFactors`,
and the window envelope bound of `RosserEnvelope`.
-/

noncomputable section

open Set Filter Topology

namespace Goldbach1745928.V7.Sieve

open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

/-- `real_level_to_natCeil_geometry` for `1 ≤ s`. -/
theorem real_level_geometry {z Δ s : ℝ} (hz : 2 ≤ z) (hΔ : 0 < Δ)
    (hs : s = Real.log Δ / Real.log z) (hslo : 1 ≤ s) :
    2 ≤ Nat.floor Δ + 1 ∧ Δ < ((Nat.floor Δ + 1 : ℕ) : ℝ) ∧
      z < ((Nat.floor Δ + 1 : ℕ) : ℝ) ^ (1 / s) ∧
      2 ≤ ⌈((Nat.floor Δ + 1 : ℕ) : ℝ) ^ (1 / s)⌉₊ := by
  have hzpos : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hspos : 0 < s := by linarith
  have hΔeq : Δ = z ^ s := by
    rw [Real.rpow_def_of_pos hzpos, hs]
    have hcancel : Real.log z * (Real.log Δ / Real.log z) = Real.log Δ := by
      field_simp
    rw [hcancel, Real.exp_log hΔ]
  have hzΔ : z ≤ Δ := by
    rw [hΔeq]
    calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ z ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hslo
  have hD2 : 2 ≤ Nat.floor Δ + 1 := by
    have : 2 ≤ Nat.floor Δ := Nat.le_floor (hz.trans hzΔ)
    omega
  have hΔD : Δ < ((Nat.floor Δ + 1 : ℕ) : ℝ) := by
    simpa using Nat.lt_floor_add_one Δ
  have hroot : Δ ^ (1 / s) = z := by
    rw [hΔeq, ← Real.rpow_mul hzpos.le]
    have hmul : s * (1 / s) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  have hrootlt : z < ((Nat.floor Δ + 1 : ℕ) : ℝ) ^ (1 / s) := by
    rw [← hroot]
    exact Real.rpow_lt_rpow hΔ.le hΔD (by positivity)
  have hzceil : 2 ≤ ⌈((Nat.floor Δ + 1 : ℕ) : ℝ) ^ (1 / s)⌉₊ := by
    have : (2 : ℕ) < ⌈((Nat.floor Δ + 1 : ℕ) : ℝ) ^ (1 / s)⌉₊ :=
      Nat.lt_ceil.mpr (hz.trans_lt hrootlt)
    omega
  exact ⟨hD2, hΔD, hrootlt, hzceil⟩

theorem sieveProduct_nonneg (S : BoundingSieve) :
    0 ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
  unfold AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
  apply Finset.prod_nonneg
  intro p hp
  have hpDvd : p ∣ S.prodPrimes :=
    (Nat.mem_primeFactors_of_ne_zero S.prodPrimes_ne_zero).mp hp |>.2
  exact sub_nonneg.mpr
    (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp) hpDvd).le

/-- Upper all-depth consumer at a natural Suzuki coordinate, for every `s > 1`
(goldbach-lean's `upperRosserDensity_at_natCeil_of_allDepth` with the window
`[3/2,4]` removed; its proof only uses `s > 1`). -/
theorem upperRosserDensity_at_natCeil_of_allDepth'
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (S : BoundingSieve)
    {C K d Δ : ℝ} (hall : ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2)
    (D : ℕ) (s : ℝ)
    (hD : 2 ≤ D) (hs1 : 1 < s)
    (hsSigma : s ≤ sourceSigma (D : ℝ) d)
    (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hcut : ∀ p ∈ S.prodPrimes.primeFactors,
      p < ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let m : ℕ := S.prodPrimes.primeFactors.card
  let N : ℕ := 2 * m + 1
  have hNodd : Odd N := by dsimp [N]; exact ⟨m, by omega⟩
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.odd_iff.mp hNodd]
    linarith
  have hSuzuki := hall N hN1 D (by omega) hD s hsdom hsSigma hz2
  have hfinite := finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
    H hH m hs1
  have hVeq : suzukiVProduct S (z : ℝ) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    unfold suzukiVProduct
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => hp.1
    · intro hp
      exact ⟨hp, by simpa [z] using hcut p hp⟩
  have hzD : z ≤ D := by
    apply Nat.ceil_le.mpr
    have hbase : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    have hexp : 1 / s ≤ (1 : ℝ) := by
      rw [div_le_one (by linarith : 0 < s)]
      linarith
    simpa [z] using Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D := by
    intro p hp
    exact lt_of_lt_of_le (hcut p hp) hzD
  have hexact := upperRosserSuzukiExactBridge S D z (by omega) hlevel
    (by simpa [z] using hcut)
  dsimp only [N, m, z] at hSuzuki hexact ⊢
  rw [hVeq] at hSuzuki
  have hprod := sieveProduct_nonneg S
  calc
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
          suzukiActualT S
            (2 * S.prodPrimes.primeFactors.card + 1) D z := by
              simpa [z] using hexact
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
          (finiteSourceLayer 1 2
              (2 * S.prodPrimes.primeFactors.card + 1) s +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H
                (2 * S.prodPrimes.primeFactors.card + 1)
                (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          gcongr
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          have hf := hfinite
          dsimp [m] at hf
          nlinarith

private theorem hsrc16 : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
  constructor <;> norm_num

/-- **Rosser–Iwaniec upper linear sieve** for all `1 < s ≤ s₁`. -/
theorem rosserIwaniecUpper : RosserIwaniecUpper := by
  obtain ⟨C1min, -, hall⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc16
  obtain ⟨-, -, C, -, -, hC, hdepth⟩ := hall C1min le_rfl
  intro K ρ s₁ _hK hρ
  let K' : ℝ := max 2 K
  have hK' : 2 ≤ K' := le_max_left _ _
  have hKK' : K ≤ K' := le_max_right _ _
  obtain ⟨Dσ, -, hDσ⟩ := exists_sourceSigma_fixed_lower_threshold 16 s₁ (by norm_num)
  have herrEv := eventually_suzuki_error_window jr1965Section13HatLayers
    jr1965Section13HatSourceContract.toSection13HatContract (C := C) (K := K')
    (d := 16) (Δ := 1 / 2) (ρ := ρ) (s₁ := s₁) (by linarith) (by norm_num) (by norm_num) hρ
  obtain ⟨DE, hDE⟩ := eventually_atTop.1 herrEv
  refine ⟨max 2 (max Dσ DE), ?_⟩
  intro S z Δ s hz₀ hz2 hΔ hlocal hcut hs hs1 hs₁
  have hzσ : Dσ ≤ z := (le_max_left Dσ DE).trans ((le_max_right _ _).trans hz₀)
  have hzE : DE ≤ z := (le_max_right Dσ DE).trans ((le_max_right _ _).trans hz₀)
  obtain ⟨hD2, -, hzroot, hzceil⟩ := real_level_geometry hz2 hΔ hs hs1.le
  set D : ℕ := Nat.floor Δ + 1 with hDdef
  have hzD : z < (D : ℝ) := by
    have hrootD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ D by omega))
        ((div_le_one (by linarith : 0 < s)).2 (by linarith))
    exact hzroot.trans_le hrootD
  have hsσ : s ≤ sourceSigma (D : ℝ) 16 := hs₁.trans (hDσ _ (hzσ.trans hzD.le))
  have hcutCeil : ∀ p ∈ S.prodPrimes.primeFactors, p < ⌈(D : ℝ) ^ (1 / s)⌉₊ :=
    fun p hp => Nat.lt_ceil.mpr ((hcut p hp).trans_lt hzroot)
  have hlocal' : HasDimensionOneLocalProductBound S K' :=
    HasDimensionOneLocalProductBound.mono hlocal hKK'
  have hmain := upperRosserDensity_at_natCeil_of_allDepth' jr1965Section13HatLayers
    jr1965Section13HatSourceContract S (hdepth S K' hK' hlocal') D s hD2 hs1 hsσ hzceil
    hcutCeil
  have herr := hDE (D : ℝ) (hzE.trans hzD.le) (2 * S.prodPrimes.primeFactors.card + 1) s
    hs1.le hs₁
  rw [suzukiContinuousUpperFactor_eq_jr1965F hs1] at hmain
  have hV := sieveProduct_nonneg S
  have := mul_le_mul_of_nonneg_left herr.2.le hV
  nlinarith

/-- **Rosser–Iwaniec lower linear sieve** for all `2 ≤ s ≤ s₁`. -/
theorem rosserIwaniecLower : RosserIwaniecLower := by
  obtain ⟨C1min, -, hall⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc16
  obtain ⟨-, -, C, -, -, hC, hdepth⟩ := hall C1min le_rfl
  intro K ρ s₁ _hK hρ
  let K' : ℝ := max 2 K
  have hK' : 2 ≤ K' := le_max_left _ _
  have hKK' : K ≤ K' := le_max_right _ _
  obtain ⟨Dσ, -, hDσ⟩ := exists_sourceSigma_fixed_lower_threshold 16 s₁ (by norm_num)
  have herrEv := eventually_suzuki_error_window jr1965Section13HatLayers
    jr1965Section13HatSourceContract.toSection13HatContract (C := C) (K := K')
    (d := 16) (Δ := 1 / 2) (ρ := ρ) (s₁ := s₁) (by linarith) (by norm_num) (by norm_num) hρ
  obtain ⟨DE, hDE⟩ := eventually_atTop.1 herrEv
  refine ⟨max 2 (max Dσ DE), ?_⟩
  intro S z Δ s hz₀ hz2 hΔ hlocal hcut hs hs2 hs₁
  have hzσ : Dσ ≤ z := (le_max_left Dσ DE).trans ((le_max_right _ _).trans hz₀)
  have hzE : DE ≤ z := (le_max_right Dσ DE).trans ((le_max_right _ _).trans hz₀)
  obtain ⟨hD2, -, hzroot, hzceil⟩ := real_level_geometry hz2 hΔ hs (by linarith)
  set D : ℕ := Nat.floor Δ + 1 with hDdef
  have hzD : z < (D : ℝ) := by
    have hrootD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ D by omega))
        ((div_le_one (by linarith : 0 < s)).2 (by linarith))
    exact hzroot.trans_le hrootD
  have hsσ : s ≤ sourceSigma (D : ℝ) 16 := hs₁.trans (hDσ _ (hzσ.trans hzD.le))
  have hcutCeil : ∀ p ∈ S.prodPrimes.primeFactors, p < ⌈(D : ℝ) ^ (1 / s)⌉₊ :=
    fun p hp => Nat.lt_ceil.mpr ((hcut p hp).trans_lt hzroot)
  have hcutReal : ∀ p ∈ S.prodPrimes.primeFactors,
      (p : ℝ) < (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) := fun p hp => by exact_mod_cast hcutCeil p hp
  have hlocal' : HasDimensionOneLocalProductBound S K' :=
    HasDimensionOneLocalProductBound.mono hlocal hKK'
  have hmain := hdepth S K' hK' hlocal' D hD2 s hs2 hsσ hzceil
  simp only at hmain
  rw [suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S hcutReal,
    ← mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hcutCeil,
    suzukiContinuousLowerFactor_eq_jr1965f hs2] at hmain
  have herr := hDE (D : ℝ) (hzE.trans hzD.le)
    (2 * ((suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / s)⌉₊).card + 1)) s (by linarith) hs₁
  have hV := sieveProduct_nonneg S
  have := mul_le_mul_of_nonneg_left herr.2.le hV
  nlinarith

/-- Conversion to V7's normalized profiles: `F = 2e^γ · 𝓕`. -/
theorem jr1965F_eq_normConst_mul_vF (s : ℝ) : jr1965F s = normConst * vF s := by
  unfold vF; field_simp [normConst_pos.ne']

/-- Conversion to V7's normalized profiles: `f = 2e^γ · 𝔣`. -/
theorem jr1965f_eq_normConst_mul_vf (s : ℝ) : jr1965f s = normConst * vf s := by
  unfold vf; field_simp [normConst_pos.ne']

end Goldbach1745928.V7.Sieve
