import Goldbach1745928.V7.Spectral.LargeSieveL7Split
import Goldbach1745928.V7.Spectral.LargeSieveL7P3

/-!
# L7c: the per-modulus bilinear form of `∫_0^∞ cos(x cosh u) H(u) du` and its splitting (spec1)

`Bh c M α β = ∑_{m,n ∈ M} α_m β_n S(m,n;c) ∫_0^∞ cos(x_{mn} cosh u) H(u) du`,
`x_{mn} = 4π√m√n/c`.  With `F θ = trigForm c θ M M α β cos` and
`Fs θ = trigForm c θ M M α' β' sin` (`α'_m = α_m/√m`):
`Bh = ∫_0^{u₀} H(u)(F(cosh u) − F 1) − (∫_{u₀}^∞ H) F 1 − (H(u₀)/sinh u₀)(c/4π) Fs(cosh u₀)
     − (c/4π) ∫_{u₀}^∞ R(u) Fs(cosh u) du`.
-/

open Real MeasureTheory Set Filter Finset

namespace Goldbach1745928.V7.Spectral.L7

open L6 P3

noncomputable def xmn (c : ℕ) (m n : ℤ) : ℝ := 4 * π * Real.sqrt m * Real.sqrt n / c

/-- `α_m / √m`. -/
noncomputable def wInv (α : ℤ → ℂ) (m : ℤ) : ℂ := α m / (Real.sqrt m : ℂ)

/-- `α_m √m`. -/
noncomputable def wSq (α : ℤ → ℂ) (m : ℤ) : ℂ := α m * (Real.sqrt m : ℂ)

noncomputable def Bh (K : ℝ) (c : ℕ) (M : Finset ℤ) (α β : ℤ → ℂ) : ℂ :=
  ∑ m ∈ M, ∑ n ∈ M, α m * β n * kloosterman m n c *
    ((∫ u in Ioi (0 : ℝ), Real.cos (xmn c m n * Real.cosh u) * ksHr K u : ℝ) : ℂ)

lemma sum2_mul_integral (M : Finset ℤ) (w : ℤ → ℤ → ℂ) (f : ℤ → ℤ → ℝ → ℝ) (μ : Measure ℝ)
    (hf : ∀ m ∈ M, ∀ n ∈ M, Integrable (f m n) μ) :
    ∑ m ∈ M, ∑ n ∈ M, w m n * ((∫ u, f m n u ∂μ : ℝ) : ℂ) =
      ∫ u, ∑ m ∈ M, ∑ n ∈ M, w m n * (f m n u : ℂ) ∂μ := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [integral_const_mul, integral_complex_ofReal]
    · exact fun n hn => ((hf m hm n hn).ofReal).const_mul _
  · exact fun m hm => integrable_finsetSum _ fun n hn => ((hf m hm n hn).ofReal).const_mul _

lemma xmn_mul (c : ℕ) (m n : ℤ) (θ : ℝ) :
    xmn c m n * θ = 4 * π * θ * Real.sqrt m * Real.sqrt n / c := by
  unfold xmn; ring

lemma xmn_one (c : ℕ) (m n : ℤ) :
    xmn c m n = 4 * π * 1 * Real.sqrt m * Real.sqrt n / c := by
  unfold xmn; ring

lemma xmn_pos {c : ℕ} (hc : 0 < c) {m n : ℤ} (hm : 0 < (m : ℝ)) (hn : 0 < (n : ℝ)) :
    0 < xmn c m n := by
  have := Real.sqrt_pos.2 hm; have := Real.sqrt_pos.2 hn
  have : (0 : ℝ) < c := by exact_mod_cast hc
  unfold xmn; positivity

lemma div_xmn {c : ℕ} (hc : 0 < c) {m n : ℤ} (hm : 0 < (m : ℝ)) (hn : 0 < (n : ℝ)) (y : ℝ) :
    y / xmn c m n = (c / (4 * π)) * (1 / Real.sqrt m) * (1 / Real.sqrt n) * y := by
  have := (Real.sqrt_pos.2 hm).ne'; have := (Real.sqrt_pos.2 hn).ne'
  have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have := Real.pi_pos.ne'
  unfold xmn; field_simp

lemma integrable_trig_H (hK : 1 ≤ K) {u₀ : ℝ} (x : ℝ) :
    IntegrableOn (fun u => (Real.cos (x * Real.cosh u) - Real.cos x) * ksHr K u) (Ioc 0 u₀) := by
  have hc : Continuous (fun u => (Real.cos (x * Real.cosh u) - Real.cos x) * ksHr K u) :=
    ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh)).sub
      continuous_const).mul (continuous_ksHr hK)
  exact (hc.integrableOn_Icc (a := 0) (b := u₀)).mono_set Ioc_subset_Icc_self

lemma integrable_R_sin (hK : 1 ≤ K) {u₀ : ℝ} (hu₀ : 0 < u₀) (x : ℝ) :
    IntegrableOn (fun u => ksR K u * (Real.sin (x * Real.cosh u) / x)) (Ioi u₀) := by
  refine (integrableOn_ksR hK hu₀).mul_bdd (c := 1 / |x|) ?_ ?_
  · exact ((Real.continuous_sin.comp (continuous_const.mul Real.continuous_cosh)).div_const
      x).aestronglyMeasurable
  · exact Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)

/-- **L7c**: the splitting of `Bh` at `u₀`. -/
theorem Bh_split {K : ℝ} (hK : 1 ≤ K) {c : ℕ} (hc : 0 < c) {M : Finset ℤ}
    (hM : ∀ m ∈ M, 0 < (m : ℝ)) (α β : ℤ → ℂ) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    Bh K c M α β =
      (∫ u in Ioc 0 u₀, (ksHr K u : ℂ) *
        (trigForm c (Real.cosh u) M M α β Real.cos - trigForm c 1 M M α β Real.cos))
      - ((∫ u in Ioi u₀, ksHr K u : ℝ) : ℂ) * trigForm c 1 M M α β Real.cos
      - ((ksHr K u₀ / Real.sinh u₀ * (c / (4 * π)) : ℝ) : ℂ) *
          trigForm c (Real.cosh u₀) M M (wInv α) (wInv β) Real.sin
      - ((c / (4 * π) : ℝ) : ℂ) *
          ∫ u in Ioi u₀, (ksR K u : ℂ) * trigForm c (Real.cosh u) M M (wInv α) (wInv β) Real.sin := by
  set w : ℤ → ℤ → ℂ := fun m n => α m * β n * kloosterman m n c
  have hsplit : ∀ m ∈ M, ∀ n ∈ M,
      ((∫ u in Ioi (0 : ℝ), Real.cos (xmn c m n * Real.cosh u) * ksHr K u : ℝ) : ℂ) =
        ((∫ u in Ioc 0 u₀, (Real.cos (xmn c m n * Real.cosh u) - Real.cos (xmn c m n)) *
            ksHr K u : ℝ) : ℂ)
        - ((Real.cos (xmn c m n) : ℝ) : ℂ) * ((∫ u in Ioi u₀, ksHr K u : ℝ) : ℂ)
        - ((ksHr K u₀ / Real.sinh u₀ * (Real.sin (xmn c m n * Real.cosh u₀) / xmn c m n) : ℝ) : ℂ)
        - ((∫ u in Ioi u₀, ksR K u * (Real.sin (xmn c m n * Real.cosh u) / xmn c m n) : ℝ) : ℂ) := by
    intro m hm n hn
    rw [ms_split hK (xmn_pos hc (hM m hm) (hM n hn)) hu₀, intervalIntegral.integral_of_le hu₀.le]
    push_cast; ring
  have e0 : Bh K c M α β = ∑ m ∈ M, ∑ n ∈ M, w m n *
      (((∫ u in Ioc 0 u₀, (Real.cos (xmn c m n * Real.cosh u) - Real.cos (xmn c m n)) *
            ksHr K u : ℝ) : ℂ)
        - ((Real.cos (xmn c m n) : ℝ) : ℂ) * ((∫ u in Ioi u₀, ksHr K u : ℝ) : ℂ)
        - ((ksHr K u₀ / Real.sinh u₀ * (Real.sin (xmn c m n * Real.cosh u₀) / xmn c m n) : ℝ) : ℂ)
        - ((∫ u in Ioi u₀, ksR K u * (Real.sin (xmn c m n * Real.cosh u) / xmn c m n) : ℝ) : ℂ)) := by
    unfold Bh
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    rw [hsplit m hm n hn]
  simp only [mul_sub, Finset.sum_sub_distrib] at e0
  rw [e0]
  have h1 : ∑ m ∈ M, ∑ n ∈ M, w m n *
      ((∫ u in Ioc 0 u₀, (Real.cos (xmn c m n * Real.cosh u) - Real.cos (xmn c m n)) *
            ksHr K u : ℝ) : ℂ) = ∫ u in Ioc 0 u₀, (ksHr K u : ℂ) *
        (trigForm c (Real.cosh u) M M α β Real.cos - trigForm c 1 M M α β Real.cos) := by
    rw [sum2_mul_integral M w _ _ (fun m _ n _ => integrable_trig_H hK _)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [trigForm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [w]
    rw [xmn_mul, xmn_one]; push_cast; ring
  have h2 : ∑ m ∈ M, ∑ n ∈ M, w m n *
      (((Real.cos (xmn c m n) : ℝ) : ℂ) * ((∫ u in Ioi u₀, ksHr K u : ℝ) : ℂ)) =
      ((∫ u in Ioi u₀, ksHr K u : ℝ) : ℂ) * trigForm c 1 M M α β Real.cos := by
    simp only [trigForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [w]
    rw [xmn_one]; ring
  have h3 : ∑ m ∈ M, ∑ n ∈ M, w m n *
      ((ksHr K u₀ / Real.sinh u₀ * (Real.sin (xmn c m n * Real.cosh u₀) / xmn c m n) : ℝ) : ℂ) =
      ((ksHr K u₀ / Real.sinh u₀ * (c / (4 * π)) : ℝ) : ℂ) *
          trigForm c (Real.cosh u₀) M M (wInv α) (wInv β) Real.sin := by
    simp only [trigForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    simp only [w, wInv]
    rw [div_xmn hc (hM m hm) (hM n hn), xmn_mul]; push_cast; ring
  have h4 : ∑ m ∈ M, ∑ n ∈ M, w m n *
      ((∫ u in Ioi u₀, ksR K u * (Real.sin (xmn c m n * Real.cosh u) / xmn c m n) : ℝ) : ℂ) =
      ((c / (4 * π) : ℝ) : ℂ) *
          ∫ u in Ioi u₀, (ksR K u : ℂ) * trigForm c (Real.cosh u) M M (wInv α) (wInv β) Real.sin := by
    rw [sum2_mul_integral M w _ _ (fun m _ n _ => integrable_R_sin hK hu₀ _),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [trigForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    simp only [w, wInv]
    rw [div_xmn hc (hM m hm) (hM n hn), xmn_mul]; push_cast; ring
  rw [h1, h2, h3, h4]

-- APPEND
end Goldbach1745928.V7.Spectral.L7
