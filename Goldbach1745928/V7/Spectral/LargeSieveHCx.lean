import Mathlib

/-!
# L6''a: complex derivatives of `G(z) = P(z) tanh(πz) e^{-z²/K²}`

`P(z) = z (z² + 1/4)/(z² + 4) = z − (15/4) z/(z² + 4)`.  Used for the `K`-uniform bound
`|H_K(u)| ≤ C e^{-5u/2}/u²` (contour shift to `Im z = 5/4`, then two integrations by parts).
-/

noncomputable section

open Complex Real

namespace Goldbach1745928.V7.Spectral.L6c

def cT (z : ℂ) : ℂ := Complex.sinh (π * z) / Complex.cosh (π * z)
def cS (z : ℂ) : ℂ := 1 - cT z ^ 2
def cw (z : ℂ) : ℂ := (z ^ 2 + 4)⁻¹
def cw1 (z : ℂ) : ℂ := -2 * z * cw z ^ 2
def cw2 (z : ℂ) : ℂ := -2 * cw z ^ 2 + 8 * z ^ 2 * cw z ^ 3
def cP (z : ℂ) : ℂ := z - 15 / 4 * z * cw z
def cP1 (z : ℂ) : ℂ := 1 - 15 / 4 * (cw z + z * cw1 z)
def cP2 (z : ℂ) : ℂ := -(15 / 4) * (2 * cw1 z + z * cw2 z)
def cg (K : ℝ) (z : ℂ) : ℂ := Complex.exp (-(z ^ 2) / (K : ℂ) ^ 2)
def cg1 (K : ℝ) (z : ℂ) : ℂ := -(2 / (K : ℂ) ^ 2) * z * cg K z
def cg2 (K : ℝ) (z : ℂ) : ℂ := (4 * z ^ 2 / (K : ℂ) ^ 4 - 2 / (K : ℂ) ^ 2) * cg K z
def cF0 (z : ℂ) : ℂ := cP z * cT z
def cF1 (z : ℂ) : ℂ := cP1 z * cT z + cP z * (π * cS z)
def cF2 (z : ℂ) : ℂ :=
  cP2 z * cT z + 2 * cP1 z * (π * cS z) + cP z * (π * (-2 * cT z * (π * cS z)))
def cG0 (K : ℝ) (z : ℂ) : ℂ := cF0 z * cg K z
def cG1 (K : ℝ) (z : ℂ) : ℂ := cF1 z * cg K z + cF0 z * cg1 K z
def cG2 (K : ℝ) (z : ℂ) : ℂ := cF2 z * cg K z + 2 * cF1 z * cg1 K z + cF0 z * cg2 K z

/-- Points where all the formulas are valid. -/
def Good (z : ℂ) : Prop := Complex.cosh (π * z) ≠ 0 ∧ z ^ 2 + 4 ≠ 0

lemma hasDerivAt_cT {z : ℂ} (hz : Complex.cosh (π * z) ≠ 0) :
    HasDerivAt cT (π * cS z) z := by
  have h1 : HasDerivAt (fun z : ℂ => (π : ℂ) * z) π z := by
    simpa using (hasDerivAt_id' z).const_mul (π : ℂ)
  have hs := (Complex.hasDerivAt_sinh _).comp z h1
  have hc := (Complex.hasDerivAt_cosh _).comp z h1
  refine (hs.fun_div hc hz).congr_deriv ?_
  simp only [Function.comp]
  unfold cS cT
  have e := Complex.cosh_sq_sub_sinh_sq ((π : ℂ) * z)
  field_simp

lemma hasDerivAt_cS {z : ℂ} (hz : Complex.cosh (π * z) ≠ 0) :
    HasDerivAt cS (-2 * cT z * (π * cS z)) z := by
  refine (((hasDerivAt_cT hz).fun_pow 2).const_sub 1).congr_deriv ?_
  simp

lemma hasDerivAt_cw {z : ℂ} (hz : z ^ 2 + 4 ≠ 0) : HasDerivAt cw (cw1 z) z := by
  have h : HasDerivAt (fun z : ℂ => z ^ 2 + 4) (2 * z) z := by
    simpa using ((hasDerivAt_id' z).fun_pow 2).add_const (4 : ℂ)
  refine (h.fun_inv hz).congr_deriv ?_
  unfold cw1 cw; field_simp

lemma hasDerivAt_cw1 {z : ℂ} (hz : z ^ 2 + 4 ≠ 0) : HasDerivAt cw1 (cw2 z) z := by
  refine (((hasDerivAt_id' z).const_mul (-2 : ℂ)).fun_mul
    ((hasDerivAt_cw hz).fun_pow 2)).congr_deriv ?_
  unfold cw2 cw1; simp; ring

lemma hasDerivAt_cP {z : ℂ} (hz : z ^ 2 + 4 ≠ 0) : HasDerivAt cP (cP1 z) z := by
  refine ((hasDerivAt_id' z).fun_sub (((hasDerivAt_id' z).const_mul (15 / 4 : ℂ)).fun_mul
    (hasDerivAt_cw hz))).congr_deriv ?_
  unfold cP1; simp; ring

lemma hasDerivAt_cP1 {z : ℂ} (hz : z ^ 2 + 4 ≠ 0) : HasDerivAt cP1 (cP2 z) z := by
  refine ((((hasDerivAt_cw hz).fun_add ((hasDerivAt_id' z).fun_mul
    (hasDerivAt_cw1 hz))).const_mul (15 / 4 : ℂ)).const_sub 1).congr_deriv ?_
  unfold cP2; simp; ring

lemma hasDerivAt_cg (K : ℝ) (z : ℂ) : HasDerivAt (cg K) (cg1 K z) z := by
  have h : HasDerivAt (fun z : ℂ => -(z ^ 2) / (K : ℂ) ^ 2) (-(2 * z) / (K : ℂ) ^ 2) z := by
    simpa using ((hasDerivAt_id' z).fun_pow 2).fun_neg.div_const ((K : ℂ) ^ 2)
  refine h.cexp.congr_deriv ?_
  unfold cg1 cg; ring

lemma hasDerivAt_cg1 (K : ℝ) (z : ℂ) : HasDerivAt (cg1 K) (cg2 K z) z := by
  refine (((hasDerivAt_id' z).const_mul (-(2 / (K : ℂ) ^ 2))).fun_mul
    (hasDerivAt_cg K z)).congr_deriv ?_
  unfold cg2 cg1
  by_cases hK : (K : ℂ) = 0
  · simp [hK]
  · field_simp; ring

lemma hasDerivAt_cF0 {z : ℂ} (hz : Good z) : HasDerivAt cF0 (cF1 z) z :=
  ((hasDerivAt_cP hz.2).fun_mul (hasDerivAt_cT hz.1)).congr_deriv (by unfold cF1; ring)

lemma hasDerivAt_cF1 {z : ℂ} (hz : Good z) : HasDerivAt cF1 (cF2 z) z := by
  refine (((hasDerivAt_cP1 hz.2).fun_mul (hasDerivAt_cT hz.1)).fun_add
    ((hasDerivAt_cP hz.2).fun_mul ((hasDerivAt_cS hz.1).const_mul (π : ℂ)))).congr_deriv ?_
  unfold cF2; ring

lemma hasDerivAt_cG0 (K : ℝ) {z : ℂ} (hz : Good z) : HasDerivAt (cG0 K) (cG1 K z) z :=
  ((hasDerivAt_cF0 hz).fun_mul (hasDerivAt_cg K z)).congr_deriv (by unfold cG1; ring)

lemma hasDerivAt_cG1 (K : ℝ) {z : ℂ} (hz : Good z) : HasDerivAt (cG1 K) (cG2 K z) z := by
  refine (((hasDerivAt_cF1 hz).fun_mul (hasDerivAt_cg K z)).fun_add
    ((hasDerivAt_cF0 hz).fun_mul (hasDerivAt_cg1 K z))).congr_deriv ?_
  unfold cG2; ring

/-- The line `Im z = 5/4`. -/
def ln (t : ℝ) : ℂ := (t : ℂ) + (5 / 4 : ℝ) * I

lemma ln_re (t : ℝ) : (ln t).re = t := by simp [ln]
lemma ln_im (t : ℝ) : (ln t).im = 5 / 4 := by simp [ln]

lemma hasDerivAt_line {f f' : ℂ → ℂ} {t : ℝ} (h : HasDerivAt f (f' (ln t)) (ln t)) :
    HasDerivAt (fun s : ℝ => f (ln s)) (f' (ln t)) t := by
  have h2 : HasDerivAt (fun w : ℂ => f (w + (5 / 4 : ℝ) * I)) (f' (ln t)) (t : ℂ) := by
    have := h.comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).add_const ((5 / 4 : ℝ) * I))
    rw [mul_one] at this
    exact this
  simpa [ln] using h2.comp_ofReal

end Goldbach1745928.V7.Spectral.L6c
