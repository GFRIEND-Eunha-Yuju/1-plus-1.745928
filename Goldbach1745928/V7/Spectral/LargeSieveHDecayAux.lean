import Goldbach1745928.V7.Spectral.LargeSieveKSDef
import Goldbach1745928.V7.Spectral.LargeSieveKernel

/-!
# Auxiliary lemmas for the decay of `H_K` (owner: spec1)

The holomorphic extension `ksF K u` of `t ↦ h_K(t) t tanh(πt) e^{2itu}` to the strip
`0 ≤ Im z ≤ 5/4` (removing the singularity of `tanh(πz)` at `z = i/2` via `dslope`), and
the norm estimates used for the contour shift.
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

lemma norm_sinh_sq (x y : ℝ) :
    ‖Complex.sinh (x + y * I)‖ ^ 2 = Real.sinh x ^ 2 + Real.sin y ^ 2 := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Complex.sq_norm]
  have : (Real.sinh x : ℂ) * (Real.cos y : ℂ) + (Real.cosh x : ℂ) * ((Real.sin y : ℂ) * I) =
      ((Real.sinh x * Real.cos y : ℝ) : ℂ) + ((Real.cosh x * Real.sin y : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.normSq_add_mul_I]
  have h1 := Real.cosh_sq x
  have h2 := Real.sin_sq_add_cos_sq y
  nlinarith [h1, h2]

lemma norm_cosh_sq (x y : ℝ) :
    ‖Complex.cosh (x + y * I)‖ ^ 2 = Real.sinh x ^ 2 + Real.cos y ^ 2 := by
  rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Complex.sq_norm]
  have : (Real.cosh x : ℂ) * (Real.cos y : ℂ) + (Real.sinh x : ℂ) * ((Real.sin y : ℂ) * I) =
      ((Real.cosh x * Real.cos y : ℝ) : ℂ) + ((Real.sinh x * Real.sin y : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.normSq_add_mul_I]
  have h1 := Real.cosh_sq x
  have h2 := Real.sin_sq_add_cos_sq y
  nlinarith [h1, h2]

lemma norm_ratio_le (z : ℂ) (h : z.im ^ 2 ≤ 25 / 16) :
    ‖(z ^ 2 + 1 / 4) / (z ^ 2 + 4)‖ ≤ 1 := by
  have hre : (z ^ 2 + 4).re = z.re ^ 2 - z.im ^ 2 + 4 := by simp [pow_two]
  have hlow : z.re ^ 2 - z.im ^ 2 + 4 ≤ ‖z ^ 2 + 4‖ := hre ▸ Complex.re_le_norm _
  have hup : ‖z ^ 2 + 1 / 4‖ ≤ z.re ^ 2 + z.im ^ 2 + 1 / 4 := by
    calc ‖z ^ 2 + 1 / 4‖ ≤ ‖z ^ 2‖ + ‖(1 / 4 : ℂ)‖ := norm_add_le _ _
      _ = z.re ^ 2 + z.im ^ 2 + 1 / 4 := by
        rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]; norm_num; ring
  have hpos : 0 < ‖z ^ 2 + 4‖ := by nlinarith [sq_nonneg z.re]
  rw [norm_div, div_le_one hpos]
  nlinarith

lemma norm_ksGauss (K : ℝ) (z : ℂ) :
    ‖Complex.exp (-(z ^ 2) / (K : ℂ) ^ 2)‖ = Real.exp (-(z.re ^ 2 - z.im ^ 2) / K ^ 2) :=
  norm_lsKernel K z

lemma norm_ksGauss_le (K : ℝ) (hK : 1 ≤ K) (z : ℂ) (h : z.im ^ 2 ≤ 25 / 16) :
    ‖Complex.exp (-(z ^ 2) / (K : ℂ) ^ 2)‖ ≤
      Real.exp (25 / 16) * Real.exp (-(1 / K ^ 2) * z.re ^ 2) := by
  rw [norm_ksGauss, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hK0 : 0 < K ^ 2 := by positivity
  have : z.im ^ 2 / K ^ 2 ≤ 25 / 16 := by
    rw [div_le_iff₀ hK0]; nlinarith [sq_nonneg z.im]
  have e : -(z.re ^ 2 - z.im ^ 2) / K ^ 2 = -(1 / K ^ 2) * z.re ^ 2 + z.im ^ 2 / K ^ 2 := by
    field_simp; ring
  rw [e]; linarith

lemma norm_cexp_phase (u : ℝ) (z : ℂ) :
    ‖Complex.exp (2 * I * z * u)‖ = Real.exp (-(2 * z.im * u)) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma pi_mul_eq (z : ℂ) : (Real.pi : ℂ) * z = ((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * I := by
  conv_lhs => rw [← Complex.re_add_im z]
  push_cast; ring

lemma cosh_half : Complex.cosh ((Real.pi : ℂ) * (I / 2)) = 0 := by
  have : (Real.pi : ℂ) * (I / 2) = ((Real.pi : ℂ) / 2) * I := by ring
  rw [this, Complex.cosh_mul_I, Complex.cos_pi_div_two]

lemma cosh_ne_zero_strip (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im ≤ 5 / 4) (hz : z ≠ I / 2) :
    Complex.cosh ((Real.pi : ℂ) * z) ≠ 0 := by
  intro hc
  have hn := norm_cosh_sq (Real.pi * z.re) (Real.pi * z.im)
  rw [← pi_mul_eq, hc, norm_zero] at hn
  have hs : Real.sinh (Real.pi * z.re) = 0 := by nlinarith [sq_nonneg (Real.sinh (Real.pi * z.re)), sq_nonneg (Real.cos (Real.pi * z.im))]
  have hco : Real.cos (Real.pi * z.im) = 0 := by nlinarith [sq_nonneg (Real.sinh (Real.pi * z.re)), sq_nonneg (Real.cos (Real.pi * z.im))]
  rw [Real.sinh_eq_zero] at hs
  have hre : z.re = 0 := by
    rcases mul_eq_zero.mp hs with h | h
    · exact absurd h Real.pi_ne_zero
    · exact h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hco
  have hpi := Real.pi_pos
  have him : z.im = (2 * k + 1) / 2 := by
    have : Real.pi * z.im = Real.pi * ((2 * k + 1) / 2) := by rw [hk]; ring
    exact mul_left_cancel₀ Real.pi_ne_zero this
  have hk0 : k = 0 := by
    have a : (-1 : ℝ) < k := by linarith
    have b : (k : ℝ) < 1 := by linarith
    have a' : -1 < k := by exact_mod_cast a
    have b' : k < 1 := by exact_mod_cast b
    omega
  subst hk0
  apply hz
  apply Complex.ext <;> simp [hre, him]

/-- The removable-singularity-free denominator `D(z) = cosh(πz)/(z - i/2)`. -/
def ksD : ℂ → ℂ := dslope (fun z => Complex.cosh ((Real.pi : ℂ) * z)) (I / 2)

lemma ksD_of_ne {z : ℂ} (hz : z ≠ I / 2) :
    ksD z = Complex.cosh ((Real.pi : ℂ) * z) / (z - I / 2) := by
  unfold ksD
  rw [dslope_of_ne _ hz, slope_def_field, cosh_half, sub_zero]

lemma ksD_half : ksD (I / 2) = Real.pi * I := by
  unfold ksD
  rw [dslope_same]
  have h : HasDerivAt (fun z : ℂ => Complex.cosh ((Real.pi : ℂ) * z))
      (Complex.sinh ((Real.pi : ℂ) * (I / 2)) * Real.pi) (I / 2) := by
    have := ((hasDerivAt_id (I / 2)).const_mul (Real.pi : ℂ)).ccosh
    simpa using this
  rw [h.deriv]
  have : (Real.pi : ℂ) * (I / 2) = ((Real.pi : ℂ) / 2) * I := by ring
  rw [this, Complex.sinh_mul_I, Complex.sin_pi_div_two]; ring

lemma ksD_differentiable : Differentiable ℂ ksD := by
  have h : DifferentiableOn ℂ ksD Set.univ := by
    unfold ksD
    rw [differentiableOn_dslope Filter.univ_mem]
    intro z _
    fun_prop
  exact fun z => (h z (Set.mem_univ _)).differentiableAt Filter.univ_mem

lemma ksD_ne_zero (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im ≤ 5 / 4) : ksD z ≠ 0 := by
  by_cases hz : z = I / 2
  · subst hz; rw [ksD_half]
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  · rw [ksD_of_ne hz]
    exact div_ne_zero (cosh_ne_zero_strip z h0 h1 hz) (sub_ne_zero.mpr hz)

/-- Holomorphic extension of `t ↦ h_K(t) t tanh(πt) e^{2itu}` to the strip `0 ≤ Im z ≤ 5/4`. -/
def ksF (K u : ℝ) (z : ℂ) : ℂ :=
  Complex.sinh ((Real.pi : ℂ) * z) * (z + I / 2) / ksD z * z / (z ^ 2 + 4) *
    Complex.exp (-(z ^ 2) / (K : ℂ) ^ 2) * Complex.exp (2 * I * z * u)

lemma ksF_eq (K u : ℝ) {z : ℂ} (hz : z ≠ I / 2) :
    ksF K u z = ksKernel K z * z *
      (Complex.sinh ((Real.pi : ℂ) * z) / Complex.cosh ((Real.pi : ℂ) * z)) *
        Complex.exp (2 * I * z * u) := by
  unfold ksF ksKernel
  rw [ksD_of_ne hz]
  have hzz : (z + I / 2) * (z - I / 2) = z ^ 2 + 1 / 4 := by
    linear_combination (-1 / 4 : ℂ) * I_sq
  rw [← hzz]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

lemma sq_add_four_ne (z : ℂ) (h : z.im ^ 2 ≤ 25 / 16) : z ^ 2 + 4 ≠ 0 := by
  intro h0
  have : (z ^ 2 + 4).re = z.re ^ 2 - z.im ^ 2 + 4 := by simp [pow_two]
  rw [h0, Complex.zero_re] at this
  nlinarith [sq_nonneg z.re]

lemma ksF_differentiableAt (K u : ℝ) (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im ≤ 5 / 4) :
    DifferentiableAt ℂ (ksF K u) z := by
  have hD := ksD_ne_zero z h0 h1
  have h4 := sq_add_four_ne z (by nlinarith)
  have hDd := ksD_differentiable z
  unfold ksF
  fun_prop (disch := assumption)

lemma norm_ksF_le (K u : ℝ) (hK : 1 ≤ K) (c : ℝ) (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im ≤ 5 / 4)
    (hz : z ≠ I / 2)
    (hsc : ‖Complex.sinh ((Real.pi : ℂ) * z)‖ ≤ c * ‖Complex.cosh ((Real.pi : ℂ) * z)‖) :
    ‖ksF K u z‖ ≤ c * (|z.re| + 5 / 4) *
      (Real.exp (25 / 16) * Real.exp (-(1 / K ^ 2) * z.re ^ 2)) * Real.exp (-(2 * z.im * u)) := by
  have him : z.im ^ 2 ≤ 25 / 16 := by nlinarith
  have hc := cosh_ne_zero_strip z h0 h1 hz
  have hcpos : 0 < ‖Complex.cosh ((Real.pi : ℂ) * z)‖ := norm_pos_iff.mpr hc
  have hc0 : 0 ≤ c := by
    by_contra hneg
    rw [not_le] at hneg
    have := norm_nonneg (Complex.sinh ((Real.pi : ℂ) * z))
    nlinarith
  rw [ksF_eq K u hz, norm_mul, norm_mul, norm_mul, norm_cexp_phase]
  unfold ksKernel
  rw [norm_mul]
  have hr := norm_ratio_le z him
  have hg := norm_ksGauss_le K hK z him
  have hzn : ‖z‖ ≤ |z.re| + 5 / 4 := by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ |z.re| + 5 / 4 := by rw [abs_of_nonneg h0]; linarith
  have ht : ‖Complex.sinh ((Real.pi : ℂ) * z) / Complex.cosh ((Real.pi : ℂ) * z)‖ ≤ c := by
    rw [norm_div, div_le_iff₀ hcpos]; exact hsc
  have e1 := Real.exp_pos (-(2 * z.im * u))
  calc ‖(z ^ 2 + 1 / 4) / (z ^ 2 + 4)‖ * ‖Complex.exp (-(z ^ 2) / (K : ℂ) ^ 2)‖ * ‖z‖ *
        ‖Complex.sinh ((Real.pi : ℂ) * z) / Complex.cosh ((Real.pi : ℂ) * z)‖ *
        Real.exp (-(2 * z.im * u))
      ≤ 1 * (Real.exp (25 / 16) * Real.exp (-(1 / K ^ 2) * z.re ^ 2)) * (|z.re| + 5 / 4) * c *
        Real.exp (-(2 * z.im * u)) := by gcongr
    _ = _ := by ring

lemma sinh_le_cosh_top (t : ℝ) :
    ‖Complex.sinh ((Real.pi : ℂ) * (t + 5 / 4 * I))‖ ≤
      1 * ‖Complex.cosh ((Real.pi : ℂ) * (t + 5 / 4 * I))‖ := by
  have e : (Real.pi : ℂ) * (t + 5 / 4 * I) =
      ((Real.pi * t : ℝ) : ℂ) + ((Real.pi * (5 / 4) : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, one_mul]
  have h1 := norm_sinh_sq (Real.pi * t) (Real.pi * (5 / 4))
  have h2 := norm_cosh_sq (Real.pi * t) (Real.pi * (5 / 4))
  have hc : Real.cos (2 * (Real.pi * (5 / 4))) = 0 :=
    Real.cos_eq_zero_iff.mpr ⟨2, by push_cast; ring⟩
  rw [Real.cos_two_mul] at hc
  have hs := Real.sin_sq_add_cos_sq (Real.pi * (5 / 4))
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [h1, h2]; nlinarith

lemma sinh_le_cosh_side (z : ℂ) (hx : 1 ≤ |z.re|) :
    ‖Complex.sinh ((Real.pi : ℂ) * z)‖ ≤ 2 * ‖Complex.cosh ((Real.pi : ℂ) * z)‖ := by
  rw [pi_mul_eq]
  have h1 := norm_sinh_sq (Real.pi * z.re) (Real.pi * z.im)
  have h2 := norm_cosh_sq (Real.pi * z.re) (Real.pi * z.im)
  have hs : 1 ≤ |Real.sinh (Real.pi * z.re)| := by
    rw [Real.abs_sinh]
    have : 1 ≤ |Real.pi * z.re| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_gt_three]
    exact this.trans (Real.self_le_sinh_iff.mpr (abs_nonneg _))
  have hs2 : 1 ≤ Real.sinh (Real.pi * z.re) ^ 2 := by
    rw [← sq_abs]; nlinarith
  have hsin := Real.sin_sq_le_one (Real.pi * z.im)
  have hcos := sq_nonneg (Real.cos (Real.pi * z.im))
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [mul_pow, h1, h2]
  nlinarith

lemma sinh_le_cosh_real (t : ℝ) :
    ‖Complex.sinh ((Real.pi : ℂ) * t)‖ ≤ 1 * ‖Complex.cosh ((Real.pi : ℂ) * t)‖ := by
  have e : (Real.pi : ℂ) * t = ((Real.pi * t : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, one_mul]
  have h1 := norm_sinh_sq (Real.pi * t) 0
  have h2 := norm_cosh_sq (Real.pi * t) 0
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [h1, h2]; simp

/-- The Gaussian majorant `(|t| + 5/4) e^{-t²/K²}`. -/
lemma integrable_ksMaj (K : ℝ) (hK : 0 < K) :
    MeasureTheory.Integrable (fun t : ℝ =>
      |t| * Real.exp (-(1 / K ^ 2) * t ^ 2) + 5 / 4 * Real.exp (-(1 / K ^ 2) * t ^ 2)) :=
  (integrable_abs_gauss K hK).add
    ((integrable_exp_neg_mul_sq (b := 1 / K ^ 2) (by positivity)).const_mul _)

lemma continuous_ksF_line (K u y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 5 / 4) :
    Continuous (fun t : ℝ => ksF K u (t + y * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hd := ksF_differentiableAt K u ((t : ℂ) + y * I) (by simpa using h0) (by simpa using h1)
  exact hd.continuousAt.comp (f := fun t : ℝ => (t : ℂ) + y * I) (by fun_prop)

lemma norm_ksF_line_le (K u y : ℝ) (hK : 1 ≤ K) (t : ℝ)
    (hy : y = 0 ∨ y = 5 / 4) :
    ‖ksF K u (t + y * I)‖ ≤ Real.exp (25 / 16) * Real.exp (-(2 * y * u)) *
      (|t| * Real.exp (-(1 / K ^ 2) * t ^ 2) + 5 / 4 * Real.exp (-(1 / K ^ 2) * t ^ 2)) := by
  have hre : ((t : ℂ) + y * I).re = t := by simp
  have him : ((t : ℂ) + y * I).im = y := by simp
  have hsc : ‖Complex.sinh ((Real.pi : ℂ) * (t + y * I))‖ ≤
      1 * ‖Complex.cosh ((Real.pi : ℂ) * (t + y * I))‖ := by
    rcases hy with rfl | rfl
    · simpa using sinh_le_cosh_real t
    · have := sinh_le_cosh_top t; push_cast at this ⊢; exact this
  have hne : (t : ℂ) + y * I ≠ I / 2 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    rcases hy with rfl | rfl <;> norm_num at this
  have h0 : 0 ≤ y := by rcases hy with rfl | rfl <;> norm_num
  have h1 : y ≤ 5 / 4 := by rcases hy with rfl | rfl <;> norm_num
  have := norm_ksF_le K u hK 1 _ (by rw [him]; exact h0) (by rw [him]; exact h1) hne hsc
  rw [hre, him] at this
  refine this.trans (le_of_eq ?_)
  ring

lemma integrable_ksF_line (K u y : ℝ) (hK : 1 ≤ K) (hy : y = 0 ∨ y = 5 / 4) :
    MeasureTheory.Integrable (fun t : ℝ => ksF K u (t + y * I)) := by
  have h0 : 0 ≤ y := by rcases hy with rfl | rfl <;> norm_num
  have h1 : y ≤ 5 / 4 := by rcases hy with rfl | rfl <;> norm_num
  refine MeasureTheory.Integrable.mono'
    ((integrable_ksMaj K (by linarith)).const_mul (Real.exp (25 / 16) * Real.exp (-(2 * y * u))))
    (continuous_ksF_line K u y h0 h1).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => norm_ksF_line_le K u y hK t hy)

lemma ksH_integrand_eq (K u t : ℝ) :
    ksKernel K t * t * Real.tanh (Real.pi * t) * Real.cos (2 * t * u) =
      (ksF K u t + ksF K u ((-t : ℝ) : ℂ)) / 2 := by
  have hne : ∀ s : ℝ, (s : ℂ) ≠ I / 2 := by
    intro s h
    have := congrArg Complex.im h
    simp at this
  rw [ksF_eq K u (hne t), ksF_eq K u (hne (-t))]
  have hk : ksKernel K ((-t : ℝ) : ℂ) = ksKernel K t := by
    unfold ksKernel; push_cast; ring_nf
  rw [hk, Complex.ofReal_tanh, Complex.tanh_eq_sinh_div_cosh, Complex.ofReal_cos]
  push_cast
  rw [show (Real.pi : ℂ) * -(t : ℂ) = -((Real.pi : ℂ) * t) by ring, Complex.sinh_neg,
    Complex.cosh_neg]
  rw [show 2 * (t : ℂ) * u = 2 * t * u from rfl, Complex.cos]
  rw [show 2 * I * -(t : ℂ) * u = -(2 * t * u) * I by ring,
    show 2 * I * (t : ℂ) * u = (2 * t * u) * I by ring]
  ring

lemma ksH_eq_integral_ksF (K u : ℝ) (hK : 1 ≤ K) :
    ksH K u = ∫ t : ℝ, ksF K u t := by
  have hi : MeasureTheory.Integrable (fun t : ℝ => ksF K u t) := by
    simpa using integrable_ksF_line K u 0 hK (Or.inl rfl)
  have hi' : MeasureTheory.Integrable (fun t : ℝ => ksF K u ((-t : ℝ) : ℂ)) := hi.comp_neg
  unfold ksH
  simp_rw [ksH_integrand_eq]
  rw [MeasureTheory.integral_div, MeasureTheory.integral_add hi hi',
    MeasureTheory.integral_neg_eq_self (fun t : ℝ => ksF K u t)]
  ring

lemma ksF_rect (K u R : ℝ) :
    (∫ x : ℝ in -R..R, ksF K u x) - (∫ x : ℝ in -R..R, ksF K u (x + (5 / 4 : ℝ) * I)) +
      I • (∫ y : ℝ in (0 : ℝ)..(5 / 4 : ℝ), ksF K u (R + y * I)) -
      I • (∫ y : ℝ in (0 : ℝ)..(5 / 4 : ℝ), ksF K u ((-R : ℝ) + y * I)) = 0 := by
  have hH : DifferentiableOn ℂ (ksF K u)
      (Set.uIcc (-(R : ℂ)).re ((R : ℂ) + (5 / 4 : ℝ) * I).re ×ℂ
        Set.uIcc (-(R : ℂ)).im ((R : ℂ) + (5 / 4 : ℝ) * I).im) := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have h2 := hz.2
    simp only [neg_im, ofReal_im, neg_zero, add_im, mul_im, ofReal_re, I_im, mul_one, I_re,
      mul_zero, add_zero, zero_add] at h2
    rw [Set.uIcc_of_le (by norm_num)] at h2
    exact (ksF_differentiableAt K u z h2.1 h2.2).differentiableWithinAt
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (ksF K u) (-(R : ℂ))
    ((R : ℂ) + (5 / 4 : ℝ) * I) hH
  simpa using this

lemma exp_decay_le (b R : ℝ) (hb : 0 < b) (hR : 5 / 4 ≤ R) :
    (R + 5 / 4) * Real.exp (-b * R ^ 2) ≤ 2 / (b * R) := by
  have hR0 : 0 < R := by linarith
  have hbR : 0 < b * R ^ 2 := by positivity
  have he : b * R ^ 2 ≤ Real.exp (b * R ^ 2) := by
    linarith [Real.add_one_le_exp (b * R ^ 2)]
  have h1 : Real.exp (-b * R ^ 2) ≤ 1 / (b * R ^ 2) := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hbR he
  calc (R + 5 / 4) * Real.exp (-b * R ^ 2) ≤ (2 * R) * (1 / (b * R ^ 2)) := by
        gcongr; linarith
    _ = 2 / (b * R) := by field_simp

lemma norm_vert_le (K u x : ℝ) (hK : 1 ≤ K) (hu : 0 ≤ u) (hx : 5 / 4 ≤ |x|) :
    ‖∫ y : ℝ in (0 : ℝ)..(5 / 4 : ℝ), ksF K u (x + y * I)‖ ≤
      5 * Real.exp (25 / 16) * K ^ 2 / |x| := by
  have hK0 : 0 < K := by linarith
  have hx0 : 0 < |x| := by linarith
  have hpt : ∀ y ∈ Set.uIoc (0 : ℝ) (5 / 4), ‖ksF K u (x + y * I)‖ ≤
      4 * Real.exp (25 / 16) * K ^ 2 / |x| := by
    intro y hy
    rw [Set.uIoc_of_le (by norm_num)] at hy
    have hre : ((x : ℂ) + y * I).re = x := by simp
    have him : ((x : ℂ) + y * I).im = y := by simp
    have hne : (x : ℂ) + y * I ≠ I / 2 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      rw [this] at hx; norm_num at hx
    have hsc := sinh_le_cosh_side ((x : ℂ) + y * I) (by rw [hre]; linarith)
    have := norm_ksF_le K u hK 2 _ (by rw [him]; exact hy.1.le) (by rw [him]; exact hy.2) hne hsc
    rw [hre, him] at this
    refine this.trans ?_
    have hphase : Real.exp (-(2 * y * u)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hy.1]
    have hd := exp_decay_le (1 / K ^ 2) |x| (by positivity) hx
    rw [sq_abs] at hd
    have hE := Real.exp_pos (25 / 16)
    have hG := Real.exp_pos (-(1 / K ^ 2) * x ^ 2)
    calc 2 * (|x| + 5 / 4) * (Real.exp (25 / 16) * Real.exp (-(1 / K ^ 2) * x ^ 2)) *
          Real.exp (-(2 * y * u))
        ≤ 2 * (|x| + 5 / 4) * (Real.exp (25 / 16) * Real.exp (-(1 / K ^ 2) * x ^ 2)) * 1 := by
          gcongr
      _ = 2 * Real.exp (25 / 16) * ((|x| + 5 / 4) * Real.exp (-(1 / K ^ 2) * x ^ 2)) := by ring
      _ ≤ 2 * Real.exp (25 / 16) * (2 / (1 / K ^ 2 * |x|)) := by gcongr
      _ = 4 * Real.exp (25 / 16) * K ^ 2 / |x| := by field_simp; ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  refine this.trans (le_of_eq ?_)
  rw [show |(5 / 4 : ℝ) - 0| = 5 / 4 by norm_num]
  ring

lemma tendsto_vert (K u : ℝ) (hK : 1 ≤ K) (hu : 0 ≤ u) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Filter.Tendsto (fun R : ℝ => ∫ y : ℝ in (0 : ℝ)..(5 / 4 : ℝ), ksF K u ((s * R : ℝ) + y * I))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun R : ℝ => 5 * Real.exp (25 / 16) * K ^ 2 / R)
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop (5 / 4 : ℝ)] with R hR
  have habs : |s * R| = R := by
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]
  have := norm_vert_le K u (s * R) hK hu (by rw [habs]; exact hR)
  rwa [habs] at this

lemma ksF_shift (K u : ℝ) (hK : 1 ≤ K) (hu : 0 ≤ u) :
    ∫ t : ℝ, ksF K u t = ∫ t : ℝ, ksF K u (t + (5 / 4 : ℝ) * I) := by
  have hi0 : MeasureTheory.Integrable (fun t : ℝ => ksF K u t) := by
    simpa using integrable_ksF_line K u 0 hK (Or.inl rfl)
  have hi1 := integrable_ksF_line K u (5 / 4) hK (Or.inr rfl)
  have hA := MeasureTheory.intervalIntegral_tendsto_integral hi0 Filter.tendsto_neg_atTop_atBot
    Filter.tendsto_id
  have hB := MeasureTheory.intervalIntegral_tendsto_integral hi1 Filter.tendsto_neg_atTop_atBot
    Filter.tendsto_id
  have hV := tendsto_vert K u hK hu 1 (Or.inl rfl)
  have hW := tendsto_vert K u hK hu (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at hV hW
  have h1 := hA.sub hB
  have h2 : Filter.Tendsto (fun R : ℝ =>
      I • (∫ y : ℝ in (0 : ℝ)..(5 / 4 : ℝ), ksF K u ((-R : ℝ) + y * I)) -
        I • (∫ y : ℝ in (0 : ℝ)..(5 / 4 : ℝ), ksF K u (R + y * I)))
      Filter.atTop (nhds 0) := by
    simpa using (hW.const_smul I).sub (hV.const_smul I)
  have heq : (fun R : ℝ => (∫ x : ℝ in -R..R, ksF K u x) -
      ∫ x : ℝ in -R..R, ksF K u (x + (5 / 4 : ℝ) * I)) = fun R : ℝ =>
      I • (∫ y : ℝ in (0 : ℝ)..(5 / 4 : ℝ), ksF K u ((-R : ℝ) + y * I)) -
        I • (∫ y : ℝ in (0 : ℝ)..(5 / 4 : ℝ), ksF K u (R + y * I)) := by
    funext R
    have := ksF_rect K u R
    linear_combination this
  have h1' := h1.congr (fun R => congrFun heq R)
  have := tendsto_nhds_unique h1' h2
  exact sub_eq_zero.mp this

end Goldbach1745928.V7.Spectral
