import Goldbach1745928.V7.Spectral.Statements

/-!
# Spectral large sieve: the Gaussian test kernel (owner: spec1)

`lsKernel K z = exp(-z²/K²)`.  It is an admissible spectral test function for the
Kuznetsov formula of the second kind (`KuzTest2`, with `δ = 1/2`), it is real and `> 0` on
the whole Maass spectrum (real `κ` and exceptional `κ = it`), and `≥ e⁻¹` for `|κ| ≤ K`.
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

/-- The Gaussian spectral test function `h_K(z) = exp(-z²/K²)`. -/
def lsKernel (K : ℝ) (z : ℂ) : ℂ := Complex.exp (-(z ^ 2) / (K : ℂ) ^ 2)

lemma lsKernel_even (K : ℝ) (z : ℂ) : lsKernel K (-z) = lsKernel K z := by
  simp [lsKernel]

lemma lsKernel_differentiable (K : ℝ) : Differentiable ℂ (lsKernel K) := by
  intro z
  unfold lsKernel
  fun_prop

/-- On points with `re · im = 0` (real or purely imaginary) the kernel is real. -/
lemma lsKernel_eq_ofReal (K : ℝ) (z : ℂ) (hz : z.re * z.im = 0) :
    lsKernel K z = ((Real.exp (-(z.re ^ 2 - z.im ^ 2) / K ^ 2) : ℝ) : ℂ) := by
  unfold lsKernel
  rw [Complex.ofReal_exp]
  congr 1
  have hsq : z ^ 2 = ((z.re ^ 2 - z.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [pow_two]
    · simp [pow_two]; linarith
  rw [hsq]; push_cast; ring

lemma lsKernel_ofReal (K r : ℝ) : lsKernel K r = ((Real.exp (-(r ^ 2) / K ^ 2) : ℝ) : ℂ) := by
  rw [lsKernel_eq_ofReal K r (by simp)]; simp

/-- Norm of the kernel: `‖h_K(z)‖ = exp(-(x² - y²)/K²)`. -/
lemma norm_lsKernel (K : ℝ) (z : ℂ) :
    ‖lsKernel K z‖ = Real.exp (-(z.re ^ 2 - z.im ^ 2) / K ^ 2) := by
  unfold lsKernel
  rw [Complex.norm_exp]
  congr 1
  have : (-(z ^ 2) / (K : ℂ) ^ 2) = (-(z ^ 2)) * (((1 / K ^ 2 : ℝ)) : ℂ) := by
    push_cast; ring
  rw [this, Complex.re_mul_ofReal]
  simp [pow_two]; ring

/-- Polynomial-times-Gaussian bound: `(2 + |x|)³ exp(-x²/K²) ≤ 25 K³` for `K ≥ 1`. -/
lemma poly_gauss_le (K x : ℝ) (hK : 1 ≤ K) :
    (2 + |x|) ^ 3 * Real.exp (-(x ^ 2) / K ^ 2) ≤ 25 * K ^ 3 := by
  have hK0 : 0 < K := by linarith
  set u := |x| / K with hu
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg x) hK0.le
  have hx : |x| = K * u := by rw [hu]; field_simp
  have hx2 : x ^ 2 / K ^ 2 = u ^ 2 := by
    rw [← sq_abs, hx]; field_simp
  have hexp : 1 + u ^ 2 + u ^ 4 / 2 ≤ Real.exp (u ^ 2) := by
    have := Real.quadratic_le_exp_of_nonneg (sq_nonneg u)
    nlinarith [this]
  have hpoly : (2 + K * u) ^ 3 ≤ 25 * K ^ 3 * (1 + u ^ 2 + u ^ 4 / 2) := by
    have h1 : (2 + K * u) ^ 3 ≤ K ^ 3 * (2 + u) ^ 3 := by
      have : 2 + K * u ≤ K * (2 + u) := by nlinarith
      calc (2 + K * u) ^ 3 ≤ (K * (2 + u)) ^ 3 := by
            apply pow_le_pow_left₀ (by positivity) this
        _ = K ^ 3 * (2 + u) ^ 3 := by ring
    have h2 : (2 + u) ^ 3 ≤ 25 * (1 + u ^ 2 + u ^ 4 / 2) := by
      nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - 1), sq_nonneg (u - 3), mul_nonneg hu0 (sq_nonneg (u - 1))]
    calc (2 + K * u) ^ 3 ≤ K ^ 3 * (2 + u) ^ 3 := h1
      _ ≤ K ^ 3 * (25 * (1 + u ^ 2 + u ^ 4 / 2)) := by
          apply mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  rw [hx, neg_div, hx2, Real.exp_neg]
  have hpos := Real.exp_pos (u ^ 2)
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  calc (2 + K * u) ^ 3 ≤ 25 * K ^ 3 * (1 + u ^ 2 + u ^ 4 / 2) := hpoly
    _ ≤ 25 * K ^ 3 * Real.exp (u ^ 2) := by
        apply mul_le_mul_of_nonneg_left hexp (by positivity)

/-- The Gaussian kernel is an admissible test function of the second kind (`δ = 1/2`). -/
lemma lsKernel_test (K : ℝ) (hK : 1 ≤ K) : KuzTest2 (lsKernel K) := by
  refine ⟨1 / 2, by norm_num, lsKernel_even K, (lsKernel_differentiable K).differentiableOn,
    25 * Real.exp 1 * K ^ 3, ?_⟩
  intro z hz
  have hy : |z.im| < 1 := by linarith
  have hK0 : 0 < K := by linarith
  -- `‖h(z)‖ ≤ e · exp(-x²/K²)`
  have h1 : ‖lsKernel K z‖ ≤ Real.exp 1 * Real.exp (-(z.re ^ 2) / K ^ 2) := by
    rw [norm_lsKernel, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hy2 : z.im ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg z.im]
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    have : z.im ^ 2 / K ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have e1 : -(z.re ^ 2 - z.im ^ 2) / K ^ 2 = -(z.re ^ 2) / K ^ 2 + z.im ^ 2 / K ^ 2 := by
      ring
    rw [e1]; linarith
  have hnorm : 1 + ‖z‖ ≤ 2 + |z.re| := by
    have := Complex.norm_le_abs_re_add_abs_im z
    linarith
  have hpos : 0 < 2 + |z.re| := by positivity
  have h2 : Real.exp (-(z.re ^ 2) / K ^ 2) ≤ 25 * K ^ 3 * ((2 + |z.re|) ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact poly_gauss_le K z.re hK
  have h3 : ((2 + |z.re|) ^ 3)⁻¹ ≤ (1 + ‖z‖) ^ (-(2 + 1 / 2 : ℝ)) := by
    have hb : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc ((2 + |z.re|) ^ 3)⁻¹ ≤ ((1 + ‖z‖) ^ 3)⁻¹ := by
          apply inv_anti₀ (by positivity)
          exact pow_le_pow_left₀ (by positivity) hnorm 3
      _ = (1 + ‖z‖) ^ (-(3 : ℝ)) := by
          rw [Real.rpow_neg (by positivity)]; norm_cast
      _ ≤ (1 + ‖z‖) ^ (-(2 + 1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  calc ‖lsKernel K z‖ ≤ Real.exp 1 * Real.exp (-(z.re ^ 2) / K ^ 2) := h1
    _ ≤ Real.exp 1 * (25 * K ^ 3 * ((2 + |z.re|) ^ 3)⁻¹) := by gcongr
    _ ≤ Real.exp 1 * (25 * K ^ 3 * (1 + ‖z‖) ^ (-(2 + 1 / 2 : ℝ))) := by gcongr
    _ = 25 * Real.exp 1 * K ^ 3 * (1 + ‖z‖) ^ (-(2 + 1 / 2 : ℝ)) := by ring

/-- On the Maass spectrum the kernel is a positive real number. -/
lemma lsKernel_spec_eq {q : ℕ} (D : SpectralData q) (K : ℝ) (j : D.MaassIdx) :
    lsKernel K (D.κ j) =
      ((Real.exp (-((D.κ j).re ^ 2 - (D.κ j).im ^ 2) / K ^ 2) : ℝ) : ℂ) := by
  apply lsKernel_eq_ofReal
  rcases D.κ_spec j with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

/-- For `|κ_j| ≤ K` the kernel is `≥ e⁻¹`. -/
lemma lsKernel_spec_ge {q : ℕ} (D : SpectralData q) (K : ℝ) (hK : 1 ≤ K) (j : D.MaassIdx)
    (hj : ‖D.κ j‖ ≤ K) :
    Real.exp (-1) ≤ Real.exp (-((D.κ j).re ^ 2 - (D.κ j).im ^ 2) / K ^ 2) := by
  apply Real.exp_le_exp.mpr
  have hK2 : 0 < K ^ 2 := by positivity
  have hre : (D.κ j).re ^ 2 ≤ K ^ 2 := by
    have h1 := Complex.abs_re_le_norm (D.κ j)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans hj) 2
  rw [le_div_iff₀ hK2]
  nlinarith [sq_nonneg (D.κ j).im]

/-- `t ↦ |t| exp(-t²/K²)`, integrable majorant of the diagonal integrand. -/
lemma integrable_abs_gauss (K : ℝ) (hK : 0 < K) :
    MeasureTheory.Integrable (fun t : ℝ => |t| * Real.exp (-(1 / K ^ 2) * t ^ 2)) := by
  have := (integrable_mul_exp_neg_mul_sq (b := 1 / K ^ 2) (by positivity)).norm
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp [abs_of_pos (Real.exp_pos _)]

/-- Scaling: `∫ |t| exp(-t²/K²) dt = K² ∫ |u| exp(-u²) du`. -/
lemma integral_abs_gauss (K : ℝ) (hK : 0 < K) :
    ∫ t : ℝ, |t| * Real.exp (-(1 / K ^ 2) * t ^ 2) =
      K ^ 2 * ∫ u : ℝ, |u| * Real.exp (-(1 / 1 ^ 2) * u ^ 2) := by
  have h := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ => |t| * Real.exp (-(1 / K ^ 2) * t ^ 2)) K
  have e : ∀ u : ℝ, |K * u| * Real.exp (-(1 / K ^ 2) * (K * u) ^ 2) =
      K * (|u| * Real.exp (-(1 / 1 ^ 2) * u ^ 2)) := by
    intro u
    rw [abs_mul, abs_of_pos hK, mul_assoc]
    congr 3
    field_simp
  simp_rw [e, MeasureTheory.integral_const_mul] at h
  rw [abs_of_pos (inv_pos.mpr hK), smul_eq_mul] at h
  have hK' : K ≠ 0 := hK.ne'
  field_simp at h
  have e1 : ∀ y : ℝ, -(1 / K ^ 2) * y ^ 2 = -(y ^ 2 / K ^ 2) := fun y => by ring
  have e2 : ∀ y : ℝ, -(1 / (1:ℝ) ^ 2) * y ^ 2 = -(y ^ 2) := fun y => by ring
  simp only [e1, e2]
  linarith [h]

/-- The diagonal term: `‖∫ h_K(t) t tanh(πt) dt‖ ≤ c₀ K²` with an absolute `c₀`. -/
lemma norm_diag_le (K : ℝ) (hK : 0 < K) :
    ‖∫ t : ℝ, lsKernel K t * t * Real.tanh (Real.pi * t)‖ ≤
      (∫ u : ℝ, |u| * Real.exp (-(1 / 1 ^ 2) * u ^ 2)) * K ^ 2 := by
  rw [mul_comm, ← integral_abs_gauss K hK]
  apply MeasureTheory.norm_integral_le_of_norm_le (integrable_abs_gauss K hK)
  refine Filter.Eventually.of_forall fun t => ?_
  rw [lsKernel_ofReal, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have ht : |Real.tanh (Real.pi * t)| ≤ 1 := by
    rw [abs_le]; constructor
    · linarith [Real.neg_one_lt_tanh (Real.pi * t)]
    · linarith [Real.tanh_lt_one (Real.pi * t)]
  have e : -(t ^ 2) / K ^ 2 = -(1 / K ^ 2) * t ^ 2 := by ring
  rw [e]
  calc Real.exp (-(1 / K ^ 2) * t ^ 2) * |t| * |Real.tanh (Real.pi * t)|
      ≤ Real.exp (-(1 / K ^ 2) * t ^ 2) * |t| * 1 := by gcongr
    _ = |t| * Real.exp (-(1 / K ^ 2) * t ^ 2) := by ring

end Goldbach1745928.V7.Spectral
