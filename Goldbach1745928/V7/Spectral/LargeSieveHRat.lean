import Mathlib

/-!
# L6 leaf: the rational factors (spec1)

`w = 1/(t²+4)`, `P = t·(t²+1/4)/(t²+4) = t - (15/4)tw`, `Q = tP = t² - 15/4 + 15w`,
with derivatives and pointwise bounds.
-/

open Real

namespace Goldbach1745928.V7.Spectral.L6

noncomputable def rw0 (t : ℝ) : ℝ := (t ^ 2 + 4)⁻¹
noncomputable def rw1 (t : ℝ) : ℝ := -2 * t * rw0 t ^ 2
noncomputable def rw2 (t : ℝ) : ℝ := -2 * rw0 t ^ 2 + 8 * t ^ 2 * rw0 t ^ 3
noncomputable def rw3 (t : ℝ) : ℝ := 24 * t * rw0 t ^ 3 - 48 * t ^ 3 * rw0 t ^ 4

lemma rw0_pos (t : ℝ) : 0 < rw0 t := by unfold rw0; positivity

lemma hasDerivAt_rw0 (t : ℝ) : HasDerivAt rw0 (rw1 t) t := by
  have h : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const 4
  have := h.inv (by positivity)
  refine this.congr_deriv ?_
  simp only [rw1, rw0]; field_simp

lemma hasDerivAt_rw1 (t : ℝ) : HasDerivAt rw1 (rw2 t) t := by
  have := ((hasDerivAt_id t).const_mul (-2)).mul ((hasDerivAt_rw0 t).pow 2)
  refine this.congr_deriv ?_
  simp only [rw2, rw1, id, Pi.pow_apply]; push_cast; ring

lemma hasDerivAt_rw2 (t : ℝ) : HasDerivAt rw2 (rw3 t) t := by
  have := (((hasDerivAt_rw0 t).pow 2).const_mul (-2)).add
    ((((hasDerivAt_pow 2 t).const_mul 8)).mul ((hasDerivAt_rw0 t).pow 3))
  refine this.congr_deriv ?_
  simp only [rw3, rw1, Pi.pow_apply]; push_cast; ring

/-- Basic facts: `w ≤ 1/(1+t²)`, `w ≤ 1/4`, `t²w ≤ 1`, `|t|w ≤ 1/4`. -/
lemma rw0_facts (t : ℝ) : rw0 t ≤ 1 / (1 + t ^ 2) ∧ rw0 t ≤ 1 / 4 ∧ t ^ 2 * rw0 t ≤ 1 ∧
    |t| * rw0 t ≤ 1 / 4 := by
  have h4 : 0 < t ^ 2 + 4 := by positivity
  unfold rw0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg t])
  · rw [← div_eq_mul_inv, div_le_one h4]; linarith
  · rw [← div_eq_mul_inv, div_le_iff₀ h4]
    nlinarith [sq_abs t, sq_nonneg (|t| - 2)]

noncomputable def rP0 (t : ℝ) : ℝ := t - 15 / 4 * t * rw0 t
noncomputable def rP1 (t : ℝ) : ℝ := 1 - 15 / 4 * (rw0 t + t * rw1 t)
noncomputable def rP2 (t : ℝ) : ℝ := -(15 / 4) * (2 * rw1 t + t * rw2 t)

noncomputable def rQ0 (t : ℝ) : ℝ := t ^ 2 - 15 / 4 + 15 * rw0 t
noncomputable def rQ1 (t : ℝ) : ℝ := 2 * t + 15 * rw1 t
noncomputable def rQ2 (t : ℝ) : ℝ := 2 + 15 * rw2 t
noncomputable def rQ3 (t : ℝ) : ℝ := 15 * rw3 t

lemma hasDerivAt_rP0 (t : ℝ) : HasDerivAt rP0 (rP1 t) t := by
  have := (hasDerivAt_id t).sub (((hasDerivAt_id t).const_mul (15 / 4)).mul (hasDerivAt_rw0 t))
  refine this.congr_deriv ?_
  simp only [rP1, id]; ring

lemma hasDerivAt_rP1 (t : ℝ) : HasDerivAt rP1 (rP2 t) t := by
  have := (((hasDerivAt_rw0 t).add ((hasDerivAt_id t).mul (hasDerivAt_rw1 t))).const_mul
    (15 / 4)).const_sub 1
  refine this.congr_deriv ?_
  simp only [rP2, id]; ring

lemma hasDerivAt_rQ0 (t : ℝ) : HasDerivAt rQ0 (rQ1 t) t := by
  have := ((hasDerivAt_pow 2 t).sub_const (15 / 4)).add ((hasDerivAt_rw0 t).const_mul 15)
  refine this.congr_deriv ?_
  simp only [rQ1]; push_cast; ring

lemma hasDerivAt_rQ1 (t : ℝ) : HasDerivAt rQ1 (rQ2 t) t := by
  have := ((hasDerivAt_id t).const_mul 2).add ((hasDerivAt_rw1 t).const_mul 15)
  refine this.congr_deriv ?_
  simp only [rQ2]; ring

lemma hasDerivAt_rQ2 (t : ℝ) : HasDerivAt rQ2 (rQ3 t) t := by
  have := ((hasDerivAt_rw2 t).const_mul 15).const_add 2
  refine this.congr_deriv ?_
  simp only [rQ3]

section bounds
variable (t : ℝ)

private lemma aw (t : ℝ) : 0 ≤ |t| ∧ 0 < rw0 t ∧ |t| * rw0 t ≤ 1 / 4 ∧ |t| ^ 2 * rw0 t ≤ 1 ∧
    rw0 t ≤ 1 / 4 := by
  obtain ⟨-, h2, h3, h4⟩ := rw0_facts t
  exact ⟨abs_nonneg t, rw0_pos t, h4, by rw [sq_abs]; exact h3, h2⟩

lemma abs_rw1 : |rw1 t| = 2 * |t| * rw0 t ^ 2 := by
  unfold rw1; rw [abs_mul, abs_mul, abs_of_pos (pow_pos (rw0_pos t) 2)]; norm_num

lemma abs_rw2_le : |rw2 t| ≤ 2 * rw0 t ^ 2 + 8 * |t| ^ 2 * rw0 t ^ 3 := by
  unfold rw2
  have := rw0_pos t
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos this 2), abs_of_pos (pow_pos this 3),
    sq_abs]; norm_num

lemma abs_rw3_le : |rw3 t| ≤ 24 * |t| * rw0 t ^ 3 + 48 * |t| ^ 3 * rw0 t ^ 4 := by
  unfold rw3
  have := rw0_pos t
  refine (abs_sub _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos this 3),
    abs_of_pos (pow_pos this 4), abs_pow]; norm_num

lemma rP0_le : |rP0 t| ≤ 1 + |t| := by
  obtain ⟨a0, w0, h1, h2, h3⟩ := aw t
  unfold rP0
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos w0]; norm_num; nlinarith

lemma rP1_le : |rP1 t| ≤ 4 := by
  obtain ⟨a0, w0, h1, h2, h3⟩ := aw t
  unfold rP1
  refine (abs_sub _ _).trans ?_
  rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
  have : |rw0 t + t * rw1 t| ≤ 3 / 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos w0, abs_mul, abs_rw1]
    nlinarith [mul_nonneg a0 w0.le]
  linarith

lemma rP2_le : |rP2 t| ≤ 14 * rw0 t := by
  obtain ⟨a0, w0, h1, h2, h3⟩ := aw t
  unfold rP2
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
  have e1 : |2 * rw1 t| ≤ rw0 t := by
    rw [abs_mul, abs_rw1]; norm_num; nlinarith [mul_le_mul_of_nonneg_right h1 w0.le]
  have e2 : |t * rw2 t| ≤ 5 / 2 * rw0 t := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (abs_rw2_le t) a0).trans ?_
    have k1 : |t| * (2 * rw0 t ^ 2) ≤ 1 / 2 * rw0 t := by nlinarith
    have k2 : |t| * (8 * |t| ^ 2 * rw0 t ^ 3) ≤ 2 * rw0 t := by
      have : |t| * (8 * |t| ^ 2 * rw0 t ^ 3) = 8 * (|t| * rw0 t) * (|t| ^ 2 * rw0 t) * rw0 t := by
        ring
      rw [this]
      have := mul_le_mul h1 h2 (by positivity) (by norm_num)
      nlinarith
    nlinarith
  have := (abs_add_le _ _).trans (add_le_add e1 e2)
  nlinarith

lemma rQ0_le : |rQ0 t| ≤ t ^ 2 + 8 := by
  obtain ⟨-, w0, -, -, h3⟩ := aw t
  unfold rQ0
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos w0]
  have := (abs_sub (t ^ 2) (15 / 4)).trans (le_of_eq (by rw [abs_of_nonneg (sq_nonneg t)]))
  norm_num at this ⊢; linarith

lemma rQ1_le : |rQ1 t| ≤ 2 * |t| + 2 := by
  obtain ⟨a0, w0, h1, h2, h3⟩ := aw t
  unfold rQ1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_rw1]; norm_num; nlinarith [mul_nonneg a0 w0.le]

lemma rQ2_le : |rQ2 t| ≤ 12 := by
  obtain ⟨a0, w0, h1, h2, h3⟩ := aw t
  unfold rQ2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]; norm_num
  have := abs_rw2_le t
  have k : |t| ^ 2 * rw0 t ^ 3 ≤ 1 / 16 := by
    have : |t| ^ 2 * rw0 t ^ 3 = (|t| ^ 2 * rw0 t) * rw0 t ^ 2 := by ring
    rw [this]; nlinarith
  nlinarith

lemma rQ3_le : |rQ3 t| ≤ 68 * rw0 t := by
  obtain ⟨a0, w0, h1, h2, h3⟩ := aw t
  unfold rQ3
  rw [abs_mul]; norm_num
  refine (mul_le_mul_of_nonneg_left (abs_rw3_le t) (by norm_num)).trans ?_
  have k1 : |t| * rw0 t ^ 3 ≤ 1 / 16 * rw0 t := by
    have : |t| * rw0 t ^ 3 = (|t| * rw0 t) * rw0 t * rw0 t := by ring
    rw [this]; have := mul_le_mul h1 h3 w0.le (by norm_num); nlinarith
  have k2 : |t| ^ 3 * rw0 t ^ 4 ≤ 1 / 16 * rw0 t := by
    have : |t| ^ 3 * rw0 t ^ 4 = (|t| * rw0 t) * (|t| ^ 2 * rw0 t) * rw0 t * rw0 t := by ring
    rw [this]
    have := mul_le_mul h1 h2 (by positivity) (by norm_num)
    have := mul_le_mul this h3 w0.le (by norm_num)
    nlinarith
  nlinarith

end bounds

end Goldbach1745928.V7.Spectral.L6
