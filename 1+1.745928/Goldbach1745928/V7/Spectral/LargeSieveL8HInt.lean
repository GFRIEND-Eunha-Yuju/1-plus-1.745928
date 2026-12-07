import Goldbach1745928.V7.Spectral.LargeSieveL8HDef
import Goldbach1745928.V7.Spectral.LargeSieveL8HSum

/-!
# L8f: the finite γ-sum as one integral over u (owner: spec3)

For finite `F`: `∑_F ∑∑ ā a klTerm = (4/π²) ∫_0^∞ H(u) D(u) du` with
`D(u) = ∑_F ∑∑ ā a γ⁻¹ S (cosW (cosh u) − cosW 1)` (uses `∫ H = 0`).
-/

open Real MeasureTheory Set Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral.L8

open L6 L7

variable {K : ℝ}

/-- The subtracted kernel `cos(x cosh u) − cos x` as a complex number. -/
lemma cosW_sub (u : ℝ) (m n : ℤ) (γ : ℝ) :
    cosW (Real.cosh u) m n γ - cosW 1 m n γ =
      ((Real.cos (4 * π * Real.sqrt |(m : ℝ) * n| / γ * Real.cosh u) -
        Real.cos (4 * π * Real.sqrt |(m : ℝ) * n| / γ) : ℝ) : ℂ) := by
  unfold cosW; push_cast; ring

lemma integrableOn_cos_sub (hK : 1 ≤ K) (x : ℝ) :
    IntegrableOn (fun u => (Real.cos (x * Real.cosh u) - Real.cos x) * ksHr K u) (Ioi 0) := by
  refine (ksHr_integrableOn hK).bdd_mul (c := 2) ?_ ?_
  · exact ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh)).sub
      continuous_const).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs]
    have h1 := Real.abs_cos_le_one (x * Real.cosh u)
    have h2 := Real.abs_cos_le_one x
    calc |Real.cos (x * Real.cosh u) - Real.cos x|
        ≤ |Real.cos (x * Real.cosh u)| + |Real.cos x| := abs_sub _ _
      _ ≤ 2 := by linarith

lemma plus_sub {D : SpectralFamily} (hKz : KuznetsovHyp D) (hK : 1 ≤ K) {x : ℝ} (hx : 0 < x) :
    plusTransform (ksKernel K) x = ((4 / π ^ 2 : ℝ) : ℂ) *
      ((∫ u in Ioi (0 : ℝ), (Real.cos (x * Real.cosh u) - Real.cos x) * ksHr K u : ℝ) : ℂ) := by
  rw [plusTransform_ks_real hKz hK hx]
  congr 2
  have hc : IntegrableOn (fun u => Real.cos (x * Real.cosh u) * ksHr K u) (Ioi 0) := by
    refine (ksHr_integrableOn hK).bdd_mul (c := 1) ?_ ?_
    · exact (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have e : (fun u => (Real.cos (x * Real.cosh u) - Real.cos x) * ksHr K u) =
      fun u => Real.cos (x * Real.cosh u) * ksHr K u - Real.cos x * ksHr K u := by
    funext u; ring
  rw [e, integral_sub hc ((ksHr_integrableOn hK).const_mul _), integral_const_mul,
    ksHr_integral_zero hK, mul_zero, sub_zero]

/-- The `u`-integrand of one term. -/
noncomputable def fT (q : ℕ) (σ : SL2R) (K : ℝ) (m n : ℤ) (γ u : ℝ) : ℂ :=
  (((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
    ((cosW (Real.cosh u) m n γ - cosW 1 m n γ) * (ksHr K u : ℂ))

lemma integrableOn_fT (hK : 1 ≤ K) (q : ℕ) (σ : SL2R) (m n : ℤ) (γ : ℝ) :
    IntegrableOn (fT q σ K m n γ) (Ioi 0) := by
  unfold fT
  refine Integrable.const_mul ?_ _
  simp_rw [cosW_sub, ← Complex.ofReal_mul]
  exact (integrableOn_cos_sub hK _).ofReal

lemma klTerm_eq {D : SpectralFamily} (hKz : KuznetsovHyp D) (hK : 1 ≤ K) (q : ℕ) (σ : SL2R)
    {m n : ℤ} (hm : 0 < m) (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) :
    klTerm q σ K m n γ = ((4 / π ^ 2 : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), fT q σ K m n γ u := by
  have hx : 0 < 4 * π * Real.sqrt |(m : ℝ) * n| / γ := by
    have : (0 : ℝ) < |(m : ℝ) * n| := abs_pos.mpr (by positivity)
    positivity
  have hR : ∫ u in Ioi (0 : ℝ), fT q σ K m n γ u = (((1 : ℝ) / γ : ℝ) : ℂ) *
      kloostermanSum q σ σ m n γ * ((∫ u in Ioi (0 : ℝ),
        (Real.cos (4 * π * Real.sqrt |(m : ℝ) * n| / γ * Real.cosh u) -
          Real.cos (4 * π * Real.sqrt |(m : ℝ) * n| / γ)) * ksHr K u : ℝ) : ℂ) := by
    unfold fT
    rw [integral_const_mul]
    congr 1
    rw [← integral_complex_ofReal]
    congr 1
    funext u
    rw [cosW_sub]
    push_cast
    ring
  unfold klTerm
  rw [plus_sub hKz hK hx, hR]
  ring

/-- `D(u)`. -/
noncomputable def Dsum (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) (F : Finset (modulusSet q σ σ))
    (u : ℝ) : ℂ :=
  ∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
      (cosW (Real.cosh u) m n γ - cosW 1 m n γ))

theorem sum_klTerm_eq {D : SpectralFamily} (hKz : KuznetsovHyp D) (hK : 1 ≤ K) {q : ℕ}
    {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ) (N : ℝ) (a : ℕ → ℂ)
    (F : Finset (modulusSet q σ σ)) :
    ∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * klTerm q σ K m n γ =
      ((4 / π ^ 2 : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), (ksHr K u : ℂ) * Dsum q σ N a F u := by
  obtain ⟨hq, -, hll, -⟩ := lichtmanCusp_props hc
  have hI := fun (γ : modulusSet q σ σ) (m n : ℕ) =>
    (integrableOn_fT hK q σ (m : ℤ) (n : ℤ) (γ : ℝ)).const_mul (conj (a m) * a n)
  have e : ∀ u, (ksHr K u : ℂ) * Dsum q σ N a F u = ∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * fT q σ K m n γ u := fun u => by
    unfold Dsum fT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun γ _ => integrable_finsetSum _ fun m _ =>
    integrable_finsetSum _ fun n _ => hI γ m n]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hI γ m n,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ fun n _ => hI γ m n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hγ : 0 < (γ : ℝ) := by
    obtain ⟨z, hz1, hz⟩ := modulus_eq_mul hll γ.2
    rw [hz]
    have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    positivity
  rw [klTerm_eq hKz hK q σ (by exact_mod_cast mem_dyadic_pos hm)
    (by exact_mod_cast mem_dyadic_pos hn) hγ, integral_const_mul]
  ring

end Goldbach1745928.V7.Spectral.L8
