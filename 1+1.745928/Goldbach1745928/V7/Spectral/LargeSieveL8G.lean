import Goldbach1745928.V7.Spectral.LargeSieveL8F
import Goldbach1745928.V7.Spectral.LargeSieveFubini

/-!
# L8g: Fubini for the large moduli with the difference kernel

`∑'_{γ>T} γ⁻¹ S h⁺(x) = (4/π²) ∫_0^∞ ∑'_γ dTerm(cosh u) H(u) du` for each `(m, n)`.
-/

noncomputable section

open Finset ComplexConjugate MeasureTheory

namespace Goldbach1745928.V7.Spectral

lemma plusTransform_ksD {D : SpectralFamily} (hKz : KuznetsovHyp D) (K : ℝ) (hK : 1 ≤ K)
    (x : ℝ) (hx : 0 < x) :
    plusTransform (ksKernel K) x = ((4 / Real.pi ^ 2 : ℝ) : ℂ) *
      ∫ u in Set.Ioi (0 : ℝ), ((Real.cos (x * Real.cosh u) - Real.cos x : ℝ) : ℂ) * ksH K u := by
  have hint := ksH_integrableOn K hK
  have hms := hKz.mehlerSonine (ksKernel K) (ksKernel_test K hK) x hx
  have h0 := ksH_integral_zero K hK hint
  have hc : IntegrableOn (fun u : ℝ => (Real.cos (x * Real.cosh u) : ℂ) * ksH K u)
      (Set.Ioi 0) := by
    refine hint.bdd_mul (c := 1) ?_ ?_
    · exact (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun u => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  rw [hms]
  congr 1
  have : (fun u : ℝ => ((Real.cos (x * Real.cosh u) - Real.cos x : ℝ) : ℂ) * ksH K u) =
      fun u => (Real.cos (x * Real.cosh u) : ℂ) * ksH K u - (Real.cos x : ℂ) * ksH K u := by
    funext u; push_cast; ring
  rw [this, integral_sub hc (hint.const_mul _), integral_const_mul, h0, mul_zero, sub_zero]
  rfl

/-- The `γ`-term of the large-moduli Fubini integrand. -/
def fubTermD (q : ℕ) (σ : SL2R) (K T : ℝ) (m n : ℤ) (γ : modulusSet q σ σ) (u : ℝ) : ℂ :=
  dTerm q σ T (Real.cosh u) m n γ * ksH K u

lemma continuous_fubTermD (q : ℕ) (σ : SL2R) (K T : ℝ) (hK : 1 ≤ K) (m n : ℤ)
    (γ : modulusSet q σ σ) : Continuous (fubTermD q σ K T m n γ) := by
  unfold fubTermD dTerm
  refine Continuous.mul ?_ (ksH_continuous K hK)
  split_ifs
  · refine continuous_const.mul ?_
    unfold cosW
    exact (Complex.continuous_ofReal.comp
      (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh))).sub
        continuous_const)).sub continuous_const
  · exact continuous_const

lemma norm_fubTermD_le {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) {CH : ℝ} (hCH : 0 ≤ CH)
    (hb : ∀ K : ℝ, 1 ≤ K → ∀ u : ℝ, 0 ≤ u → ‖ksH K u‖ ≤ CH * K ^ 2 * Real.exp (-(5 / 2) * u))
    (K T : ℝ) (hK : 1 ≤ K) (m n : ℤ) (γ : modulusSet q σ σ) {u : ℝ} (hu : 0 ≤ u) :
    ‖fubTermD q σ K T m n γ u‖ ≤ 2 * (4 * Real.pi * Real.sqrt |(m : ℝ) * n|) ^ 2 * CH * K ^ 2 *
      (1 / (γ : ℝ) ^ 2) * Real.exp (-(1 / 2) * u) := by
  obtain ⟨z, hz, hγz⟩ := modulus_eq_mul hll γ.2
  have hγ1 : (1 : ℝ) ≤ γ := by
    rw [hγz]; exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (by exact_mod_cast hz)
  have hγ0 : (0 : ℝ) < γ := by linarith
  have hS := norm_kloostermanSum_le_succ hσ hdi m n hγ0
  have hW := norm_cosW_le (Real.cosh u) m n γ
  have hW1 := norm_cosW_le 1 m n γ
  have hH := hb K hK u hu
  have hE := cosh_sq_mul_exp_le hu
  have hc1 := Real.one_le_cosh u
  set x0 := 4 * Real.pi * Real.sqrt |(m : ℝ) * n|
  set g : ℝ := (γ : ℝ) with hg
  have hR : 0 ≤ 2 * x0 ^ 2 * CH * K ^ 2 * (1 / g ^ 2) * Real.exp (-(1 / 2) * u) := by positivity
  unfold fubTermD dTerm
  split_ifs
  swap
  · rw [zero_mul, norm_zero]; exact hR
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hW' : ‖cosW (Real.cosh u) m n γ - cosW 1 m n γ‖ ≤ x0 ^ 2 * Real.cosh u ^ 2 / g ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have e1 : (x0 / g * Real.cosh u) ^ 2 / 2 = x0 ^ 2 * Real.cosh u ^ 2 / (2 * g ^ 2) := by
      field_simp
    have e2 : (x0 / g * 1) ^ 2 / 2 = x0 ^ 2 / (2 * g ^ 2) := by field_simp
    rw [e1] at hW; rw [e2] at hW1
    have : x0 ^ 2 / (2 * g ^ 2) ≤ x0 ^ 2 * Real.cosh u ^ 2 / (2 * g ^ 2) := by
      have : x0 ^ 2 ≤ x0 ^ 2 * Real.cosh u ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
      gcongr
    calc _ ≤ x0 ^ 2 * Real.cosh u ^ 2 / (2 * g ^ 2) + x0 ^ 2 * Real.cosh u ^ 2 / (2 * g ^ 2) := by
          linarith
      _ = _ := by field_simp; ring
  have hS' : 1 / g * ‖kloostermanSum q σ σ m n γ‖ ≤ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hγ0]; linarith
  calc 1 / g * ‖kloostermanSum q σ σ m n γ‖ * ‖cosW (Real.cosh u) m n γ - cosW 1 m n γ‖ *
        ‖ksH K u‖
      ≤ 2 * (x0 ^ 2 * Real.cosh u ^ 2 / g ^ 2) * (CH * K ^ 2 * Real.exp (-(5 / 2) * u)) := by
        gcongr
    _ = 2 * x0 ^ 2 * CH * K ^ 2 * (1 / g ^ 2) *
          (Real.cosh u ^ 2 * Real.exp (-(5 / 2) * u)) := by field_simp
    _ ≤ 2 * x0 ^ 2 * CH * K ^ 2 * (1 / g ^ 2) * Real.exp (-(1 / 2) * u) := by gcongr

/-- The large-moduli part of the Kloosterman side. -/
def kSideL (q : ℕ) (σ : SL2R) (T : ℝ) (m n : ℤ) (φ : ℝ → ℂ) : ℂ :=
  ∑' γ : modulusSet q σ σ, if T < (γ : ℝ) then (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
    kloostermanSum q σ σ m n γ * φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) else 0

/-- Fubini for one pair `(m, n)`, large moduli. -/
lemma kSideL_ks {D : SpectralFamily} (hKz : KuznetsovHyp D) (K : ℝ) (hK : 1 ≤ K)
    {q : ℕ} {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ) (T : ℝ) (m n : ℤ)
    (hmn : (m : ℝ) * n ≠ 0) :
    kSideL q σ T m n (plusTransform (ksKernel K)) =
        ((4 / Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ), ∑' γ, fubTermD q σ K T m n γ u ∧
      IntegrableOn (fun u => ∑' γ, fubTermD q σ K T m n γ u) (Set.Ioi 0) := by
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  have := modulusSet_countable hll
  obtain ⟨CH, hCH, hb⟩ := ksH_bound
  set x0 := 4 * Real.pi * Real.sqrt |(m : ℝ) * n| with hx0
  have hx0pos : 0 < x0 := by
    have : 0 < Real.sqrt |(m : ℝ) * n| := Real.sqrt_pos.mpr (abs_pos.mpr hmn)
    positivity
  have hsum := summable_modulus_inv_sq hq hll
  set A := 2 * x0 ^ 2 * CH * K ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hexp := exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hbd : ∀ γ : modulusSet q σ σ, ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖fubTermD q σ K T m n γ u‖ ≤ A * (1 / (γ : ℝ) ^ 2) * Real.exp (-(1 / 2) * u) :=
    fun γ u hu => norm_fubTermD_le hq hσ hll hdi hCH hb K T hK m n γ (le_of_lt hu)
  have hint_t : ∀ γ : modulusSet q σ σ, IntegrableOn (fubTermD q σ K T m n γ) (Set.Ioi 0) := by
    intro γ
    refine Integrable.mono' (hexp.const_mul (A * (1 / (γ : ℝ) ^ 2)))
      (continuous_fubTermD q σ K T hK m n γ).aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi (hbd γ)
  set I := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * u) with hI
  have hsumI : Summable fun γ : modulusSet q σ σ =>
      ∫ u in Set.Ioi (0 : ℝ), ‖fubTermD q σ K T m n γ u‖ := by
    refine Summable.of_nonneg_of_le (fun γ => integral_nonneg fun _ => norm_nonneg _)
      (fun γ => ?_) ((hsum.mul_left A).mul_right I)
    rw [hI, ← integral_const_mul]
    exact setIntegral_mono_on (hint_t γ).norm (hexp.const_mul _) measurableSet_Ioi (hbd γ)
  have hfub := integral_tsum_of_summable_integral_norm hint_t hsumI
  constructor
  · unfold kSideL
    rw [← hfub, ← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    have hγ0 : (0 : ℝ) < γ := γ.2.1
    unfold fubTermD dTerm
    split_ifs with hT
    · rw [plusTransform_ksD hKz K hK _ (by positivity)]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      congr 1; funext u
      simp only [cosW]; push_cast; ring_nf
    · simp
  · refine Integrable.mono' (hexp.const_mul (A * ∑' γ : modulusSet q σ σ, 1 / (γ : ℝ) ^ 2)) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine continuousOn_tsum (fun γ => (continuous_fubTermD q σ K T hK m n γ).continuousOn)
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

end Goldbach1745928.V7.Spectral
