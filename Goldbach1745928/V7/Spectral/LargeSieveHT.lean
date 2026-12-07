import Mathlib

/-!
# L6 leaf: `T = tanh(π t)`, `S = 1 - T²` and derivatives of `Q·T` (spec1)

`T' = π S`, `S' = -2π T S`; for `Q` with derivatives `Q₁, Q₂, Q₃`:
`D₁ = Q₁T + πQS`, `D₂ = Q₂T + 2πQ₁S - 2π²QTS`,
`D₃ = Q₃T + 3πQ₂S - 6π²Q₁TS - 2π³QS² + 4π³QT²S`.
-/

open Real

namespace Goldbach1745928.V7.Spectral.L6

noncomputable def tT (t : ℝ) : ℝ := Real.tanh (π * t)
noncomputable def tS (t : ℝ) : ℝ := 1 - tT t ^ 2

lemma tS_eq (t : ℝ) : tS t = 1 / Real.cosh (π * t) ^ 2 := by
  have hc : Real.cosh (π * t) ≠ 0 := (Real.cosh_pos _).ne'
  unfold tS tT
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_div_iff (pow_ne_zero 2 hc)]
  field_simp
  have := Real.cosh_sq_sub_sinh_sq (π * t)
  linarith

lemma hasDerivAt_tT (t : ℝ) : HasDerivAt tT (π * tS t) t := by
  have hc : Real.cosh (π * t) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : HasDerivAt (fun t => π * t) π t := by simpa using (hasDerivAt_id t).const_mul π
  have hs := (Real.hasDerivAt_sinh (π * t)).comp t h1
  have hc' := (Real.hasDerivAt_cosh (π * t)).comp t h1
  have := hs.div hc' hc
  have he : tT = fun t => Real.sinh (π * t) / Real.cosh (π * t) := by
    ext s; simp [tT, Real.tanh_eq_sinh_div_cosh]
  rw [he]
  refine this.congr_deriv ?_
  rw [tS_eq]
  simp only [Function.comp]
  field_simp
  have := Real.cosh_sq_sub_sinh_sq (π * t)
  nlinarith

lemma hasDerivAt_tS (t : ℝ) : HasDerivAt tS (-2 * π * tT t * tS t) t := by
  have := ((hasDerivAt_tT t).pow 2).const_sub 1
  refine this.congr_deriv ?_
  push_cast; ring

lemma abs_tT_le (t : ℝ) : |tT t| ≤ 1 := by
  unfold tT; rw [abs_le]; constructor
  · exact (Real.neg_one_lt_tanh _).le
  · exact (Real.tanh_lt_one _).le

lemma tS_nonneg (t : ℝ) : 0 ≤ tS t := by
  rw [tS_eq]; positivity

lemma tS_le_one (t : ℝ) : tS t ≤ 1 := by
  unfold tS; nlinarith [sq_nonneg (tT t)]

/-- `(1 + |t|)⁴ S(t) ≤ 4`. -/
lemma tS_weight (t : ℝ) : (1 + |t|) ^ 4 * tS t ≤ 4 := by
  rw [tS_eq]
  have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  have ht := abs_nonneg t
  have h1 : Real.exp (π * |t|) / 2 ≤ Real.cosh (π * t) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos pi_pos, Real.cosh_eq]
    have := Real.exp_pos (-(π * |t|)); linarith
  have hx : 0 ≤ π * |t| := by positivity
  have h2 : 1 + π * |t| + (π * |t|) ^ 2 / 2 ≤ Real.exp (π * |t|) := by
    have := Real.quadratic_le_exp_of_nonneg hx; linarith
  have hp := pi_gt_three
  have a : 2 * |t| ≤ π * |t| := by nlinarith
  have b : |t| ^ 2 ≤ (π * |t|) ^ 2 / 2 := by
    rw [mul_pow]; have := sq_nonneg |t|; nlinarith
  have h3 : (1 + |t|) ^ 2 ≤ 1 + π * |t| + (π * |t|) ^ 2 / 2 := by nlinarith
  have h4 : (1 + |t|) ^ 2 ≤ 2 * Real.cosh (π * t) := by linarith
  have h5 : ((1 + |t|) ^ 2) ^ 2 ≤ (2 * Real.cosh (π * t)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h4 2
  nlinarith

lemma tS_le_inv (t : ℝ) {k : ℕ} (hk : k ≤ 2) : (1 + |t|) ^ k * tS t ≤ 4 / (1 + t ^ 2) := by
  have hw := tS_weight t
  have hS := tS_nonneg t
  have ht := abs_nonneg t
  have h1 : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t]
  have h2 : (1 + |t|) ^ k ≤ (1 + |t|) ^ 2 := pow_le_pow_right₀ (by linarith) hk
  rw [le_div_iff₀ (by positivity)]
  calc (1 + |t|) ^ k * tS t * (1 + t ^ 2) ≤ (1 + |t|) ^ 2 * tS t * (1 + |t|) ^ 2 := by gcongr
    _ = (1 + |t|) ^ 4 * tS t := by ring
    _ ≤ 4 := hw

section QT
variable (Q Q1 Q2 Q3 : ℝ → ℝ)

noncomputable def qD0 (t : ℝ) : ℝ := Q t * tT t
noncomputable def qD1 (t : ℝ) : ℝ := Q1 t * tT t + π * Q t * tS t
noncomputable def qD2 (t : ℝ) : ℝ :=
  Q2 t * tT t + 2 * π * Q1 t * tS t - 2 * π ^ 2 * Q t * tT t * tS t
noncomputable def qD3 (t : ℝ) : ℝ :=
  Q3 t * tT t + 3 * π * Q2 t * tS t - 6 * π ^ 2 * Q1 t * tT t * tS t
    - 2 * π ^ 3 * Q t * tS t ^ 2 + 4 * π ^ 3 * Q t * tT t ^ 2 * tS t

variable {Q Q1 Q2 Q3}

lemma hasDerivAt_qD0 (h0 : ∀ t, HasDerivAt Q (Q1 t) t) (t : ℝ) :
    HasDerivAt (qD0 Q) (qD1 Q Q1 t) t := by
  have := (h0 t).mul (hasDerivAt_tT t)
  refine this.congr_deriv ?_
  simp only [qD1]; ring

lemma hasDerivAt_qD1 (h0 : ∀ t, HasDerivAt Q (Q1 t) t) (h1 : ∀ t, HasDerivAt Q1 (Q2 t) t)
    (t : ℝ) : HasDerivAt (qD1 Q Q1) (qD2 Q Q1 Q2 t) t := by
  have := ((h1 t).mul (hasDerivAt_tT t)).add
    (((h0 t).const_mul π).mul (hasDerivAt_tS t))
  refine this.congr_deriv ?_
  simp only [qD2]; ring

lemma hasDerivAt_qD2 (h0 : ∀ t, HasDerivAt Q (Q1 t) t) (h1 : ∀ t, HasDerivAt Q1 (Q2 t) t)
    (h2 : ∀ t, HasDerivAt Q2 (Q3 t) t) (t : ℝ) :
    HasDerivAt (qD2 Q Q1 Q2) (qD3 Q Q1 Q2 Q3 t) t := by
  have := (((h2 t).mul (hasDerivAt_tT t)).add
    (((h1 t).const_mul (2 * π)).mul (hasDerivAt_tS t))).sub
    ((((h0 t).const_mul (2 * π ^ 2)).mul (hasDerivAt_tT t)).mul (hasDerivAt_tS t))
  refine this.congr_deriv ?_
  simp only [qD3, Pi.mul_apply]; ring

end QT

end Goldbach1745928.V7.Spectral.L6
