import Goldbach1745928.V7.Spectral.LargeSieveKSDef
import Goldbach1745928.V7.Spectral.LargeSieveReduction

/-!
# Properties of the Kim–Sarnak kernel `h_K` (owner: spec1)

Admissibility (`KuzTest2`), reality and nonnegativity on the spectrum, the lower bound
`h_K(κ) ≥ e⁻¹/16` for `|κ| ≤ K`, `Im κ ≤ 7/64`, and the diagonal bound
`‖∫ h_K(t) t tanh(πt) dt‖ ≤ c₀ K²`.
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

lemma ksKernel_eq_mul (K : ℝ) (z : ℂ) :
    ksKernel K z = (z ^ 2 + 1 / 4) / (z ^ 2 + 4) * lsKernel K z := rfl

lemma ksKernel_ofReal (K r : ℝ) :
    ksKernel K r = (((r ^ 2 + 1 / 4) / (r ^ 2 + 4) * Real.exp (-(r ^ 2) / K ^ 2) : ℝ) : ℂ) := by
  unfold ksKernel; push_cast; ring

lemma ksKernel_eq_ofReal (K : ℝ) (z : ℂ) (hz : z.re * z.im = 0) :
    ksKernel K z = ((((z.re ^ 2 - z.im ^ 2) + 1 / 4) / ((z.re ^ 2 - z.im ^ 2) + 4) *
      Real.exp (-(z.re ^ 2 - z.im ^ 2) / K ^ 2) : ℝ) : ℂ) := by
  have hsq : z ^ 2 = ((z.re ^ 2 - z.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [pow_two]
    · simp [pow_two]; linarith
  unfold ksKernel
  rw [hsq]; push_cast; ring

lemma ks_den_ge (z : ℂ) (hz : |z.im| < 3 / 2) : 1 / 4 ≤ ‖z ^ 2 + 4‖ := by
  have hfac : z ^ 2 + 4 = (z - 2 * I) * (z + 2 * I) := by linear_combination 4 * I_sq
  have h1 : 1 / 2 ≤ ‖z - 2 * I‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have : (z - 2 * I).im = z.im - 2 := by simp
    rw [this, abs_lt] at *
    rw [abs_of_neg (by linarith)]; linarith
  have h2 : 1 / 2 ≤ ‖z + 2 * I‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have : (z + 2 * I).im = z.im + 2 := by simp
    rw [this, abs_lt] at *
    rw [abs_of_pos (by linarith)]; linarith
  rw [hfac, norm_mul]
  nlinarith

lemma ks_ratio_le (z : ℂ) (hz : |z.im| < 3 / 2) : ‖(z ^ 2 + 1 / 4) / (z ^ 2 + 4)‖ ≤ 16 := by
  have hd := ks_den_ge z hz
  have hn : ‖z ^ 2 + 1 / 4‖ ≤ ‖z ^ 2 + 4‖ + 15 / 4 := by
    have : z ^ 2 + 1 / 4 = (z ^ 2 + 4) - 15 / 4 := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    have : ‖(15 / 4 : ℂ)‖ = 15 / 4 := by
      rw [show (15 / 4 : ℂ) = ((15 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      norm_num
    rw [this]
  rw [norm_div, div_le_iff₀ (by linarith)]
  linarith

theorem ksKernel_test (K : ℝ) (hK : 1 ≤ K) : KuzTest2 (ksKernel K) := by
  refine ⟨1, by norm_num, fun z => by simp [ksKernel], ?_,
    16 * Real.exp (9 / 4) * (25 * K ^ 3 * 8), ?_⟩
  · intro z hz
    have hz' : |z.im| < 3 / 2 := by have : |z.im| < 1 / 2 + 1 := hz; linarith
    have hne : z ^ 2 + 4 ≠ 0 := by
      intro h; have := ks_den_ge z hz'; rw [h, norm_zero] at this; linarith
    have : ksKernel K = fun z => (z ^ 2 + 1 / 4) / (z ^ 2 + 4) * lsKernel K z := rfl
    rw [this]
    apply DifferentiableAt.differentiableWithinAt
    have hd : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) z := (differentiableAt_id (x := z)).pow 2
    exact ((hd.add_const _).div (hd.add_const _) hne).mul (lsKernel_differentiable K z)
  intro z hz
  have hy : |z.im| < 3 / 2 := by linarith
  have hK0 : 0 < K := by linarith
  have h1 : ‖lsKernel K z‖ ≤ Real.exp (9 / 4) * Real.exp (-(z.re ^ 2) / K ^ 2) := by
    rw [norm_lsKernel, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hy2 : z.im ^ 2 ≤ 9 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg z.im]
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    have : z.im ^ 2 / K ^ 2 ≤ 9 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg z.im]
    have e1 : -(z.re ^ 2 - z.im ^ 2) / K ^ 2 = -(z.re ^ 2) / K ^ 2 + z.im ^ 2 / K ^ 2 := by
      ring
    rw [e1]; linarith
  have hnorm : 1 + ‖z‖ ≤ 2 * (2 + |z.re|) := by
    have := Complex.norm_le_abs_re_add_abs_im z
    linarith [abs_nonneg z.re]
  have hpos : 0 < 2 + |z.re| := by positivity
  have h2 : Real.exp (-(z.re ^ 2) / K ^ 2) ≤ 25 * K ^ 3 * ((2 + |z.re|) ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact poly_gauss_le K z.re hK
  have h3 : ((2 + |z.re|) ^ 3)⁻¹ ≤ 8 * (1 + ‖z‖) ^ (-(2 + 1 : ℝ)) := by
    have hB : 0 < 1 + ‖z‖ := by positivity
    calc ((2 + |z.re|) ^ 3)⁻¹ ≤ 8 * ((1 + ‖z‖) ^ 3)⁻¹ := by
          rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          have := pow_le_pow_left₀ (by positivity) hnorm 3
          nlinarith
      _ = 8 * (1 + ‖z‖) ^ (-(2 + 1 : ℝ)) := by
          congr 1;
          rw [show (2 + 1 : ℝ) = 3 by norm_num, Real.rpow_neg (by positivity)]; norm_cast
  rw [ksKernel_eq_mul, norm_mul]
  calc ‖(z ^ 2 + 1 / 4) / (z ^ 2 + 4)‖ * ‖lsKernel K z‖
      ≤ 16 * (Real.exp (9 / 4) * Real.exp (-(z.re ^ 2) / K ^ 2)) := by
        gcongr
        exact ks_ratio_le z hy
    _ ≤ 16 * (Real.exp (9 / 4) * (25 * K ^ 3 * ((2 + |z.re|) ^ 3)⁻¹)) := by gcongr
    _ ≤ 16 * (Real.exp (9 / 4) * (25 * K ^ 3 * (8 * (1 + ‖z‖) ^ (-(2 + 1 : ℝ))))) := by gcongr
    _ = _ := by ring

theorem ksKernel_ofReal_nonneg (K r : ℝ) : ∃ w : ℝ, 0 ≤ w ∧ ksKernel K r = w :=
  ⟨_, by positivity, ksKernel_ofReal K r⟩

theorem ksKernel_spec_nonneg {q : ℕ} (D : SpectralData q) (K : ℝ) (j : D.MaassIdx) :
    ∃ w : ℝ, 0 ≤ w ∧ ksKernel K (D.κ j) = w := by
  have hz : (D.κ j).re * (D.κ j).im = 0 := by
    rcases D.κ_spec j with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  refine ⟨_, ?_, ksKernel_eq_ofReal K _ hz⟩
  have hs : -(1 / 4 : ℝ) < (D.κ j).re ^ 2 - (D.κ j).im ^ 2 := by
    rcases D.κ_spec j with ⟨h, -⟩ | ⟨h, h1, h2⟩
    · rw [h]; nlinarith [sq_nonneg (D.κ j).re]
    · rw [h]; nlinarith
  apply mul_nonneg _ (Real.exp_pos _).le
  apply div_nonneg <;> linarith

theorem ksKernel_spec_ge {q : ℕ} (D : SpectralData q) (K : ℝ) (hK : 1 ≤ K) (j : D.MaassIdx)
    (hj : ‖D.κ j‖ ≤ K) (him : (D.κ j).im ≤ 7 / 64) : ksC0 ≤ (ksKernel K (D.κ j)).re := by
  have hz : (D.κ j).re * (D.κ j).im = 0 := by
    rcases D.κ_spec j with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  rw [ksKernel_eq_ofReal K _ hz, Complex.ofReal_re, ksC0]
  have hK2 : 0 < K ^ 2 := by positivity
  rcases D.κ_spec j with ⟨h, -⟩ | ⟨h, h1, h2⟩
  · rw [h]
    set x := (D.κ j).re
    have hre : x ^ 2 ≤ K ^ 2 := by
      have h1 := Complex.abs_re_le_norm (D.κ j)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans hj) 2
    have he : Real.exp (-1) ≤ Real.exp (-(x ^ 2 - 0 ^ 2) / K ^ 2) := by
      apply Real.exp_le_exp.mpr
      rw [le_div_iff₀ hK2]; nlinarith
    have hr : 1 / 16 ≤ (x ^ 2 - 0 ^ 2 + 1 / 4) / (x ^ 2 - 0 ^ 2 + 4) := by
      rw [le_div_iff₀ (by nlinarith [sq_nonneg x])]; nlinarith [sq_nonneg x]
    calc Real.exp (-1) / 16 = 1 / 16 * Real.exp (-1) := by ring
      _ ≤ _ := by gcongr
  · rw [h]
    set t := (D.κ j).im
    have he : 1 ≤ Real.exp (-(0 ^ 2 - t ^ 2) / K ^ 2) := by
      apply Real.one_le_exp
      apply div_nonneg _ hK2.le; nlinarith
    have hr : 1 / 32 ≤ (0 ^ 2 - t ^ 2 + 1 / 4) / (0 ^ 2 - t ^ 2 + 4) := by
      rw [le_div_iff₀ (by nlinarith)]; nlinarith
    have hE : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    calc Real.exp (-1) / 16 ≤ 1 / 32 * 1 := by linarith
      _ ≤ _ := by gcongr

theorem ksKernel_diag (K : ℝ) (hK : 1 ≤ K) :
    ‖∫ t : ℝ, ksKernel K t * t * Real.tanh (Real.pi * t)‖ ≤ gaussC * K ^ 2 := by
  have hK0 : 0 < K := by linarith
  rw [gaussC, mul_comm, ← integral_abs_gauss K hK0]
  apply MeasureTheory.norm_integral_le_of_norm_le (integrable_abs_gauss K hK0)
  refine Filter.Eventually.of_forall fun t => ?_
  rw [ksKernel_ofReal, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have ht : |Real.tanh (Real.pi * t)| ≤ 1 := by
    rw [abs_le]; constructor
    · linarith [Real.neg_one_lt_tanh (Real.pi * t)]
    · linarith [Real.tanh_lt_one (Real.pi * t)]
  have hr0 : 0 ≤ (t ^ 2 + 1 / 4) / (t ^ 2 + 4) := by positivity
  have hr1 : (t ^ 2 + 1 / 4) / (t ^ 2 + 4) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  rw [abs_mul, abs_of_nonneg hr0, abs_of_pos (Real.exp_pos _)]
  have e : -(t ^ 2) / K ^ 2 = -(1 / K ^ 2) * t ^ 2 := by ring
  rw [e]
  calc (t ^ 2 + 1 / 4) / (t ^ 2 + 4) * Real.exp (-(1 / K ^ 2) * t ^ 2) * |t| *
        |Real.tanh (Real.pi * t)|
      ≤ 1 * Real.exp (-(1 / K ^ 2) * t ^ 2) * |t| * 1 := by gcongr
    _ = |t| * Real.exp (-(1 / K ^ 2) * t ^ 2) := by ring

end Goldbach1745928.V7.Spectral
