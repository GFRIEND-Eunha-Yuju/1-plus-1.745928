import Goldbach1745928.V7.Spectral.LargeSieveSigma
import Goldbach1745928.V7.Spectral.LargeSieveHZero
import Goldbach1745928.V7.Spectral.LargeSieveHDecay
import Goldbach1745928.V7.Spectral.LargeSieveKSKernel

/-!
# Geometric half of DI Theorem 2 for the Kim–Sarnak kernel (owner: spec1)

`kloostermanBilin q σ N a h_K⁺ = (4/π²) ∫_0^∞ H_K(u) Σ(cosh u) du` (Fubini; subtracted
Mehler–Sonine), hence `‖·‖ ≤ C K² μ N^{1+δ} ‖a‖²` by `ls_sigma_bound` and `ksH_bound`.
-/

noncomputable section

open Finset ComplexConjugate MeasureTheory

namespace Goldbach1745928.V7.Spectral

lemma modulusSet_countable {q : ℕ} {σ : SL2R} (hll : LowerLeftDvd q σ) :
    Countable (modulusSet q σ σ) := by
  have : (modulusSet q σ σ).Countable := by
    refine (Set.countable_range (fun z : ℕ => (q : ℝ) * z)).mono ?_
    intro γ hγ
    obtain ⟨z, -, hz⟩ := modulus_eq_mul hll hγ
    exact ⟨z, hz.symm⟩
  exact this.to_subtype

lemma cosh_sq_mul_exp_le {u : ℝ} (hu : 0 ≤ u) :
    Real.cosh u ^ 2 * Real.exp (-(5 / 2) * u) ≤ Real.exp (-(1 / 2) * u) := by
  have h1 : Real.cosh u ≤ Real.exp u := by
    rw [Real.cosh_eq]
    have : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
    linarith
  have h0 : 0 ≤ Real.cosh u := (Real.cosh_pos u).le
  calc Real.cosh u ^ 2 * Real.exp (-(5 / 2) * u)
      ≤ Real.exp u ^ 2 * Real.exp (-(5 / 2) * u) := by gcongr
    _ = Real.exp (-(1 / 2) * u) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma norm_cosW_le (θ : ℝ) (m n : ℤ) (γ : ℝ) :
    ‖cosW θ m n γ‖ ≤ (4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ * θ) ^ 2 / 2 := by
  unfold cosW
  rw [Complex.norm_real, Real.norm_eq_abs]
  set y := 4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ * θ
  have h1 := Real.one_sub_sq_div_two_le_cos (x := y)
  have h2 := Real.cos_le_one y
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- The `γ`-term of the Fubini integrand. -/
def fubTerm (q : ℕ) (σ : SL2R) (K : ℝ) (m n : ℤ) (γ : modulusSet q σ σ) (u : ℝ) : ℂ :=
  (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * cosW (Real.cosh u) m n γ *
    ksH K u

lemma continuous_fubTerm (q : ℕ) (σ : SL2R) (K : ℝ) (hK : 1 ≤ K) (m n : ℤ)
    (γ : modulusSet q σ σ) : Continuous (fubTerm q σ K m n γ) := by
  unfold fubTerm cosW
  refine (continuous_const.mul ?_).mul (ksH_continuous K hK)
  exact Complex.continuous_ofReal.comp
    (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh))).sub continuous_const)

lemma norm_fubTerm_le {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) {CH : ℝ} (hCH : 0 ≤ CH)
    (hb : ∀ K : ℝ, 1 ≤ K → ∀ u : ℝ, 0 ≤ u → ‖ksH K u‖ ≤ CH * K ^ 2 * Real.exp (-(5 / 2) * u))
    (K : ℝ) (hK : 1 ≤ K) (m n : ℤ) (γ : modulusSet q σ σ) {u : ℝ} (hu : 0 ≤ u) :
    ‖fubTerm q σ K m n γ u‖ ≤ (4 * Real.pi * Real.sqrt |(m : ℝ) * n|) ^ 2 * CH * K ^ 2 *
      (1 / (γ : ℝ) ^ 2) * Real.exp (-(1 / 2) * u) := by
  obtain ⟨z, hz, hγz⟩ := modulus_eq_mul hll γ.2
  have hγ1 : (1 : ℝ) ≤ γ := by
    rw [hγz]; exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (by exact_mod_cast hz)
  have hγ0 : (0 : ℝ) < γ := by linarith
  have hS := norm_kloostermanSum_le_succ hσ hdi m n hγ0
  have hW := norm_cosW_le (Real.cosh u) m n γ
  have hH := hb K hK u hu
  have hE := cosh_sq_mul_exp_le hu
  set x0 := 4 * Real.pi * Real.sqrt |(m : ℝ) * n|
  set g : ℝ := (γ : ℝ) with hg
  unfold fubTerm
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hW' : ‖cosW (Real.cosh u) m n γ‖ ≤ x0 ^ 2 * Real.cosh u ^ 2 / (2 * g ^ 2) := by
    refine hW.trans (le_of_eq ?_); field_simp
  have hS' : 1 / g * ‖kloostermanSum q σ σ m n γ‖ ≤ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hγ0]; linarith
  calc 1 / g * ‖kloostermanSum q σ σ m n γ‖ * ‖cosW (Real.cosh u) m n γ‖ * ‖ksH K u‖
      ≤ 2 * (x0 ^ 2 * Real.cosh u ^ 2 / (2 * g ^ 2)) *
          (CH * K ^ 2 * Real.exp (-(5 / 2) * u)) := by gcongr
    _ = x0 ^ 2 * CH * K ^ 2 * (1 / g ^ 2) *
          (Real.cosh u ^ 2 * Real.exp (-(5 / 2) * u)) := by field_simp
    _ ≤ x0 ^ 2 * CH * K ^ 2 * (1 / g ^ 2) * Real.exp (-(1 / 2) * u) := by gcongr


lemma ksH_integrableOn (K : ℝ) (hK : 1 ≤ K) : IntegrableOn (ksH K) (Set.Ioi 0) := by
  obtain ⟨CH, -, hb⟩ := ksH_bound
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 5 / 2)).const_mul
    (CH * K ^ 2)) (ksH_continuous K hK).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
  simpa [neg_mul] using hb K hK u (le_of_lt hu)

/-- Fubini for one pair `(m, n)`: the `γ`-sum and the `u`-integral interchange. -/
lemma kloostermanSide_ks {D : SpectralFamily} (hKz : KuznetsovHyp D) (K : ℝ) (hK : 1 ≤ K)
    {q : ℕ} {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ) (m n : ℤ) (hmn : (m : ℝ) * n ≠ 0) :
    kloostermanSide q σ σ m n (plusTransform (ksKernel K)) =
        ((4 / Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ), ∑' γ, fubTerm q σ K m n γ u ∧
      IntegrableOn (fun u => ∑' γ, fubTerm q σ K m n γ u) (Set.Ioi 0) := by
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  have := modulusSet_countable hll
  obtain ⟨CH, hCH, hb⟩ := ksH_bound
  set x0 := 4 * Real.pi * Real.sqrt |(m : ℝ) * n| with hx0
  have hx0pos : 0 < x0 := by
    have : 0 < Real.sqrt |(m : ℝ) * n| := Real.sqrt_pos.mpr (abs_pos.mpr hmn)
    positivity
  have hsum := summable_modulus_inv_sq hq hll
  set A := x0 ^ 2 * CH * K ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hexp := exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hbd : ∀ γ : modulusSet q σ σ, ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖fubTerm q σ K m n γ u‖ ≤ A * (1 / (γ : ℝ) ^ 2) * Real.exp (-(1 / 2) * u) :=
    fun γ u hu => norm_fubTerm_le hq hσ hll hdi hCH hb K hK m n γ (le_of_lt hu)
  have hint_t : ∀ γ : modulusSet q σ σ, IntegrableOn (fubTerm q σ K m n γ) (Set.Ioi 0) := by
    intro γ
    refine Integrable.mono' (hexp.const_mul (A * (1 / (γ : ℝ) ^ 2)))
      (continuous_fubTerm q σ K hK m n γ).aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi (hbd γ)
  set I := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * u) with hI
  have hsumI : Summable fun γ : modulusSet q σ σ =>
      ∫ u in Set.Ioi (0 : ℝ), ‖fubTerm q σ K m n γ u‖ := by
    refine Summable.of_nonneg_of_le (fun γ => integral_nonneg fun _ => norm_nonneg _)
      (fun γ => ?_) ((hsum.mul_left A).mul_right I)
    rw [hI, ← integral_const_mul]
    exact setIntegral_mono_on (hint_t γ).norm (hexp.const_mul _) measurableSet_Ioi (hbd γ)
  have hfub := integral_tsum_of_summable_integral_norm hint_t hsumI
  constructor
  · unfold kloostermanSide
    rw [← hfub, ← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    have hγ0 : (0 : ℝ) < γ := γ.2.1
    rw [plusTransform_ks hKz K hK (ksKernel_test K hK)
      (ksH_integrableOn K hK) _ (by positivity)]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [fubTerm, cosW]; ring
  · refine Integrable.mono' (hexp.const_mul (A * ∑' γ : modulusSet q σ σ, 1 / (γ : ℝ) ^ 2)) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine continuousOn_tsum (fun γ => (continuous_fubTerm q σ K hK m n γ).continuousOn)
        (hsum.mul_left A) fun γ u hu => (hbd γ u hu).trans ?_
      have : Real.exp (-(1 / 2) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := le_of_lt (Set.mem_Ioi.mp hu); nlinarith)
      have : 0 ≤ A * (1 / (γ : ℝ) ^ 2) := by positivity
      nlinarith
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      refine tsum_of_norm_bounded ?_ fun γ => hbd γ u hu
      have := ((hsum.mul_left A).mul_right (Real.exp (-(1 / 2) * u))).hasSum
      rw [tsum_mul_right, tsum_mul_left] at this
      convert this using 1

theorem kloostermanBilin_ks_eq {D : SpectralFamily} (hKz : KuznetsovHyp D) (K : ℝ) (hK : 1 ≤ K)
    {q : ℕ} {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ) (N : ℝ) (a : ℕ → ℂ) :
    kloostermanBilin q σ N a (plusTransform (ksKernel K)) =
      ((4 / Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ), ksH K u *
        ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
          ∑' γ : modulusSet q σ σ, (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
            kloostermanSum q σ σ m n γ * cosW (Real.cosh u) m n γ := by
  have key : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N,
      conj (a m) * a n * kloostermanSide q σ σ m n (plusTransform (ksKernel K)) =
        ((4 / Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
          conj (a m) * a n * ∑' γ, fubTerm q σ K m n γ u ∧
      IntegrableOn (fun u => conj (a m) * a n * ∑' γ, fubTerm q σ K m n γ u) (Set.Ioi 0) := by
    intro m hm n hn
    have hm0 := mem_dyadic_pos hm
    have hn0 := mem_dyadic_pos hn
    have hmn : ((m : ℤ) : ℝ) * ((n : ℤ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < m := by exact_mod_cast hm0
      have : (0 : ℝ) < n := by exact_mod_cast hn0
      push_cast; positivity
    obtain ⟨h1, h2⟩ := kloostermanSide_ks hKz K hK hc m n hmn
    refine ⟨?_, h2.const_mul _⟩
    rw [h1, integral_const_mul]; ring
  unfold kloostermanBilin
  calc ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
        conj (a m) * a n * kloostermanSide q σ σ m n (plusTransform (ksKernel K))
      = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, ((4 / Real.pi ^ 2 : ℝ) : ℂ) *
          ∫ u in Set.Ioi (0 : ℝ), conj (a m) * a n * ∑' γ, fubTerm q σ K m n γ u :=
        Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => (key m hm n hn).1
    _ = ((4 / Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ), ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
          conj (a m) * a n * ∑' γ, fubTerm q σ K m n γ u := by
        rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ fun n hn => (key m hm n hn).2,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [integral_finsetSum _ fun n hn => (key m hm n hn).2, Finset.mul_sum]
    _ = _ := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        simp only [fubTerm, tsum_mul_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        ring

theorem kloostermanBilin_ks_le {D : SpectralFamily} (hKz : KuznetsovHyp D) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
        ‖kloostermanBilin q σ N a (plusTransform (ksKernel K))‖ ≤
          C * K ^ 2 * μ * N ^ (1 + δ) * l2sq N a := by
  obtain ⟨Cσ, hCσ, hσb⟩ := ls_sigma_bound δ hδ hδ1
  obtain ⟨CH, hCH, hb⟩ := ksH_bound
  set I := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * u) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hexp := exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨4 / Real.pi ^ 2 * CH * Cσ * I, by positivity, ?_⟩
  intro q σ μ hc K hK N hN a
  have hμ : 0 ≤ μ := by
    rw [lichtmanCusp_mu hc]; positivity
  have hN0 : 0 ≤ N := by linarith
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  set B := CH * K ^ 2 * (Cσ * μ * N ^ (1 + δ) * l2sq N a) with hB
  have hB0 : 0 ≤ B := by positivity
  rw [kloostermanBilin_ks_eq hKz K hK hc N a, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hint : ‖∫ u in Set.Ioi (0 : ℝ), ksH K u *
        ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
          ∑' γ : modulusSet q σ σ, (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
            kloostermanSum q σ σ m n γ * cosW (Real.cosh u) m n γ‖ ≤ B * I := by
    rw [hI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hexp.const_mul B)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    have hu0 : 0 ≤ u := le_of_lt hu
    have hc1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
    have hc0 : 0 ≤ Real.cosh u := by linarith
    have hS := hσb q σ μ hc N hN (Real.cosh u) hc1 a
    have hH := hb K hK u hu0
    have hE := cosh_sq_mul_exp_le hu0
    have hpow : (Real.cosh u * N) ^ (1 + δ) ≤ Real.cosh u ^ 2 * N ^ (1 + δ) := by
      rw [Real.mul_rpow hc0 hN0]
      gcongr
      calc Real.cosh u ^ (1 + δ) ≤ Real.cosh u ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
        _ = Real.cosh u ^ 2 := by norm_cast
    rw [norm_mul]
    calc ‖ksH K u‖ * ‖_‖
        ≤ (CH * K ^ 2 * Real.exp (-(5 / 2) * u)) *
            (Cσ * μ * (Real.cosh u ^ 2 * N ^ (1 + δ)) * l2sq N a) := by
          gcongr
          exact hS.trans (by gcongr)
      _ = B * (Real.cosh u ^ 2 * Real.exp (-(5 / 2) * u)) := by rw [hB]; ring
      _ ≤ B * Real.exp (-(1 / 2) * u) := by gcongr
  calc 4 / Real.pi ^ 2 * ‖_‖ ≤ 4 / Real.pi ^ 2 * (B * I) := by gcongr
    _ = _ := by rw [hB]; ring

end Goldbach1745928.V7.Spectral
