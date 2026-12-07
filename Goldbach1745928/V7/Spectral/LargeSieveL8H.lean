import Goldbach1745928.V7.Spectral.LargeSieveL8G
import Goldbach1745928.V7.Spectral.LargeSieveHCx5

/-!
# L8h: the `K`-uniform weight `|H_K(u)| (cosh u − 1) cosh^δ u ≤ CW e^{-u/2}`
-/

noncomputable section

open Finset ComplexConjugate MeasureTheory

namespace Goldbach1745928.V7.Spectral

lemma hC2_nonneg : 0 ≤ L6c.hC2 := by
  unfold L6c.hC2 L6c.CF2 L6c.CG2
  have := L6c.cE_pos
  have : 0 ≤ ∫ s, L6.gMaj s := integral_nonneg (fun s => L6.gMaj_nonneg s)
  have := Real.pi_pos
  positivity

/-- The weight constant. -/
def CW : ℝ := L6.hC * Real.exp 1 + L6c.hC2

lemma cosh_sub_one_le_sq {u : ℝ} (hu : |u| ≤ 1) : Real.cosh u - 1 ≤ u ^ 2 := by
  have h1 := Real.cosh_le_exp_half_sq u
  have h2 : |u ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
    linarith
  have h3 := Real.abs_exp_sub_one_le h2
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 2 / 2)] at h3
  have := le_abs_self (Real.exp (u ^ 2 / 2) - 1)
  linarith

lemma ksH_weight {K : ℝ} (hK : 1 ≤ K) {u : ℝ} (hu : 0 < u) {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) :
    ‖ksH K u‖ * ((Real.cosh u - 1) * Real.cosh u ^ δ) ≤ CW * Real.exp (-(1 / 2) * u) := by
  have hc1 := Real.one_le_cosh u
  have hcδ : Real.cosh u ^ δ ≤ Real.cosh u := by
    calc Real.cosh u ^ δ ≤ Real.cosh u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 hδ
      _ = Real.cosh u := Real.rpow_one _
  have hcδ0 : 0 ≤ Real.cosh u ^ δ := by positivity
  have hH0 := norm_nonneg (ksH K u)
  have hC0 := L6.hC_nonneg
  have hC20 := hC2_nonneg
  have hE := Real.exp_pos (-(1 / 2) * u)
  unfold CW
  rcases le_or_gt u 1 with hu1 | hu1
  · have hH := L6.ksH_le_inv_sq hK hu
    have hsq := cosh_sub_one_le_sq (u := u) (by rw [abs_of_pos hu]; exact hu1)
    have hcu : Real.cosh u ≤ Real.exp (1 / 2) := by
      refine (Real.cosh_le_exp_half_sq u).trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hlow : Real.exp (-(1 / 2)) ≤ Real.exp (-(1 / 2) * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hu2 : 0 < u ^ 2 := by positivity
    have step1 : ‖ksH K u‖ * ((Real.cosh u - 1) * Real.cosh u ^ δ) ≤
        L6.hC / u ^ 2 * (u ^ 2 * Real.exp (1 / 2)) := by
      have : 0 ≤ Real.cosh u - 1 := by linarith
      gcongr
      exact hcδ.trans hcu
    have step2 : L6.hC / u ^ 2 * (u ^ 2 * Real.exp (1 / 2)) = L6.hC * Real.exp (1 / 2) := by
      field_simp
    have step3 : L6.hC * Real.exp (1 / 2) = L6.hC * Real.exp 1 * Real.exp (-(1 / 2)) := by
      rw [mul_assoc, ← Real.exp_add]; norm_num
    have : L6.hC * Real.exp 1 * Real.exp (-(1 / 2)) ≤
        L6.hC * Real.exp 1 * Real.exp (-(1 / 2) * u) := by gcongr
    nlinarith
  · have hH := L6c.ksH_le_exp_inv_sq hK hu
    have hu2 : 1 ≤ u ^ 2 := by nlinarith
    have hH' : ‖ksH K u‖ ≤ L6c.hC2 * Real.exp (-(5 / 2) * u) := by
      refine hH.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ L6c.hC2 * Real.exp (-(5 / 2) * u) := by positivity
      rw [show -(5 / 2 * u) = -(5 / 2) * u by ring]
      nlinarith
    have hw : (Real.cosh u - 1) * Real.cosh u ^ δ ≤ Real.cosh u ^ 2 := by
      have : (Real.cosh u - 1) * Real.cosh u ^ δ ≤ Real.cosh u * Real.cosh u := by
        apply mul_le_mul (by linarith) hcδ hcδ0 (by linarith)
      nlinarith
    have hsq := cosh_sq_mul_exp_le hu.le
    calc ‖ksH K u‖ * ((Real.cosh u - 1) * Real.cosh u ^ δ)
        ≤ L6c.hC2 * Real.exp (-(5 / 2) * u) * Real.cosh u ^ 2 := by
          apply mul_le_mul hH' hw (by have : 0 ≤ Real.cosh u - 1 := by linarith
                                      positivity) (by positivity)
      _ = L6c.hC2 * (Real.cosh u ^ 2 * Real.exp (-(5 / 2) * u)) := by ring
      _ ≤ L6c.hC2 * Real.exp (-(1 / 2) * u) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ L6.hC * Real.exp 1 * Real.exp (-(1 / 2) * u) := by positivity
          nlinarith

/-- The large-moduli bilinear form. -/
def kBilinL (q : ℕ) (σ : SL2R) (T N : ℝ) (a : ℕ → ℂ) (φ : ℝ → ℂ) : ℂ :=
  ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * kSideL q σ T m n φ

theorem kBilinL_eq {D : SpectralFamily} (hKz : KuznetsovHyp D) (K : ℝ) (hK : 1 ≤ K)
    {q : ℕ} {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ) (T N : ℝ) (a : ℕ → ℂ) :
    kBilinL q σ T N a (plusTransform (ksKernel K)) =
      ((4 / Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ), ksH K u *
        ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
          ∑' γ : modulusSet q σ σ, dTerm q σ T (Real.cosh u) m n γ := by
  have key : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N,
      conj (a m) * a n * kSideL q σ T m n (plusTransform (ksKernel K)) =
        ((4 / Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
          conj (a m) * a n * ∑' γ, fubTermD q σ K T m n γ u ∧
      IntegrableOn (fun u => conj (a m) * a n * ∑' γ, fubTermD q σ K T m n γ u)
        (Set.Ioi 0) := by
    intro m hm n hn
    have hm0 := mem_dyadic_pos hm
    have hn0 := mem_dyadic_pos hn
    have hmn : ((m : ℤ) : ℝ) * ((n : ℤ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < m := by exact_mod_cast hm0
      have : (0 : ℝ) < n := by exact_mod_cast hn0
      push_cast; positivity
    obtain ⟨h1, h2⟩ := kSideL_ks hKz K hK hc T m n hmn
    refine ⟨?_, h2.const_mul _⟩
    rw [h1, integral_const_mul]; ring
  unfold kBilinL
  calc ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
        conj (a m) * a n * kSideL q σ T m n (plusTransform (ksKernel K))
      = ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, ((4 / Real.pi ^ 2 : ℝ) : ℂ) *
          ∫ u in Set.Ioi (0 : ℝ), conj (a m) * a n * ∑' γ, fubTermD q σ K T m n γ u :=
        Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => (key m hm n hn).1
    _ = ((4 / Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ), ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
          conj (a m) * a n * ∑' γ, fubTermD q σ K T m n γ u := by
        rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ fun n hn => (key m hm n hn).2,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [integral_finsetSum _ fun n hn => (key m hm n hn).2, Finset.mul_sum]
    _ = _ := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        simp only [fubTermD, tsum_mul_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        ring

/-- **L8**: large moduli, `K`-uniform. -/
theorem kBilinL_le {D : SpectralFamily} (hKz : KuznetsovHyp D) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ T : ℝ, 0 < T → ∀ a : ℕ → ℂ,
        ‖kBilinL q σ T N a (plusTransform (ksKernel K))‖ ≤
          C * (1 + 16 * Real.pi * N / T) * μ * N ^ (1 + δ) * l2sq N a := by
  obtain ⟨CU, hCU, hU⟩ := sigmaU_bound δ hδ hδ1
  set I := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * u) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hexp := exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hCW : 0 ≤ CW := by
    unfold CW; have := L6.hC_nonneg; have := hC2_nonneg; positivity
  refine ⟨4 / Real.pi ^ 2 * CU * CW * I, by positivity, ?_⟩
  intro q σ μ hc K hK N hN T hT a
  have hμ : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  set B := CU * (1 + 16 * Real.pi * N / T) * μ * N ^ (1 + δ) * l2sq N a with hB
  have hB0 : 0 ≤ B := by positivity
  rw [kBilinL_eq hKz K hK hc T N a, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hint : ‖∫ u in Set.Ioi (0 : ℝ), ksH K u *
        ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
          ∑' γ : modulusSet q σ σ, dTerm q σ T (Real.cosh u) m n γ‖ ≤ B * CW * I := by
    rw [hI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hexp.const_mul (B * CW))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    have hu0 : 0 < u := hu
    have hS := hU q σ μ hc N hN T hT (Real.cosh u) (Real.one_le_cosh u) a
    have hW := ksH_weight hK hu0 hδ.le hδ1
    rw [norm_mul]
    calc ‖ksH K u‖ * ‖_‖
        ≤ ‖ksH K u‖ * (B * ((Real.cosh u - 1) * Real.cosh u ^ δ)) := by
          gcongr
          refine hS.trans (le_of_eq ?_)
          rw [hB]; ring
      _ = B * (‖ksH K u‖ * ((Real.cosh u - 1) * Real.cosh u ^ δ)) := by ring
      _ ≤ B * (CW * Real.exp (-(1 / 2) * u)) := by gcongr
      _ = _ := by ring
  calc 4 / Real.pi ^ 2 * ‖_‖ ≤ 4 / Real.pi ^ 2 * (B * CW * I) := by gcongr
    _ = _ := by rw [hB]; ring

end Goldbach1745928.V7.Spectral
