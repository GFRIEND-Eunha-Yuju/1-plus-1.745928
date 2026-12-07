import Goldbach1745928.V7.Spectral.LargeSieveHCx
import Goldbach1745928.V7.Spectral.LargeSieveHBound
import Goldbach1745928.V7.Spectral.LargeSieveHDecayAux

/-!
# L6''b: pointwise bounds on the line `Im z = 5/4`
-/

noncomputable section

open Complex Real

namespace Goldbach1745928.V7.Spectral.L6c

open L6

lemma pi_ln (t : ℝ) : (π : ℂ) * ln t = ((π * t : ℝ) : ℂ) + ((5 * π / 4 : ℝ) : ℂ) * I := by
  unfold ln; push_cast; ring

lemma cos_five_pi_four_sq : Real.cos (5 * π / 4) ^ 2 = 1 / 2 := by
  rw [show 5 * π / 4 = π / 4 + π by ring, Real.cos_add_pi, neg_sq, Real.cos_pi_div_four,
    div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma sin_five_pi_four_sq : Real.sin (5 * π / 4) ^ 2 = 1 / 2 := by
  rw [show 5 * π / 4 = π / 4 + π by ring, Real.sin_add_pi, neg_sq, Real.sin_pi_div_four,
    div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma norm_cosh_ln_sq (t : ℝ) :
    ‖Complex.cosh (π * ln t)‖ ^ 2 = Real.sinh (π * t) ^ 2 + 1 / 2 := by
  rw [pi_ln, norm_cosh_sq, cos_five_pi_four_sq]

lemma norm_sinh_ln_sq (t : ℝ) :
    ‖Complex.sinh (π * ln t)‖ ^ 2 = Real.sinh (π * t) ^ 2 + 1 / 2 := by
  rw [pi_ln, norm_sinh_sq, sin_five_pi_four_sq]

lemma cosh_ln_ne (t : ℝ) : Complex.cosh (π * ln t) ≠ 0 := by
  intro h
  have := norm_cosh_ln_sq t
  rw [h, norm_zero] at this
  nlinarith [sq_nonneg (Real.sinh (π * t))]

lemma ln_sq_re (t : ℝ) : (ln t ^ 2 + 4).re = t ^ 2 + 39 / 16 := by
  simp [ln, pow_two]; ring

lemma norm_ln_sq (t : ℝ) : ‖ln t‖ ^ 2 = t ^ 2 + 25 / 16 := by
  rw [Complex.sq_norm, Complex.normSq_apply, ln_re, ln_im]; ring

lemma sq4_norm_ge (t : ℝ) : t ^ 2 + 39 / 16 ≤ ‖ln t ^ 2 + 4‖ := by
  rw [← ln_sq_re]; exact Complex.re_le_norm _

lemma good_ln (t : ℝ) : Good (ln t) := by
  refine ⟨cosh_ln_ne t, fun h => ?_⟩
  have := sq4_norm_ge t
  rw [h, norm_zero] at this
  nlinarith [sq_nonneg t]

lemma norm_cT_ln (t : ℝ) : ‖cT (ln t)‖ = 1 := by
  unfold cT
  rw [norm_div]
  have h1 := norm_cosh_ln_sq t
  have h2 := norm_sinh_ln_sq t
  have hc : 0 < ‖Complex.cosh (π * ln t)‖ := norm_pos_iff.mpr (cosh_ln_ne t)
  have : ‖Complex.sinh (π * ln t)‖ = ‖Complex.cosh (π * ln t)‖ := by
    have := h2.trans h1.symm
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  rw [this, div_self hc.ne']

lemma norm_cS_ln (t : ℝ) : ‖cS (ln t)‖ ≤ 2 * tS t := by
  have hc := cosh_ln_ne t
  have e : cS (ln t) = 1 / Complex.cosh (π * ln t) ^ 2 := by
    unfold cS cT
    have := Complex.cosh_sq_sub_sinh_sq ((π : ℂ) * ln t)
    field_simp
    linear_combination this
  rw [e, norm_div, norm_one, norm_pow, norm_cosh_ln_sq, tS_eq]
  have h := Real.cosh_sq (π * t)
  have hp : 0 < Real.cosh (π * t) ^ 2 := by positivity
  rw [div_le_iff₀ (by nlinarith [sq_nonneg (Real.sinh (π * t))])]
  field_simp
  nlinarith [Real.one_le_cosh (π * t)]

/-- Basic facts about `w = (z²+4)⁻¹` and `z` on the line. -/
lemma cw_facts (t : ℝ) :
    ‖cw (ln t)‖ ≤ 1 / (1 + t ^ 2) ∧ ‖cw (ln t)‖ ≤ 16 / 39 ∧ ‖ln t‖ * ‖cw (ln t)‖ ≤ 1 ∧
      (‖ln t‖ * ‖cw (ln t)‖) ^ 2 ≤ 1 / (1 + t ^ 2) ∧ ‖ln t‖ ≤ |t| + 5 / 4 := by
  have hA := sq4_norm_ge t
  have hz := norm_ln_sq t
  have hA0 : 0 < t ^ 2 + 39 / 16 := by positivity
  have hw : ‖cw (ln t)‖ ≤ 1 / (t ^ 2 + 39 / 16) := by
    unfold cw; rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hA0 hA
  have hw0 : 0 ≤ ‖cw (ln t)‖ := norm_nonneg _
  have hz0 : 0 ≤ ‖ln t‖ := norm_nonneg _
  have hwA : ‖cw (ln t)‖ * (t ^ 2 + 39 / 16) ≤ 1 := by
    rwa [le_div_iff₀ hA0] at hw
  have h1 : ‖cw (ln t)‖ ≤ 1 / (1 + t ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 : ‖cw (ln t)‖ ≤ 16 / 39 := by nlinarith [sq_nonneg t]
  have hzw2 : (‖ln t‖ * ‖cw (ln t)‖) ^ 2 ≤ 1 / (1 + t ^ 2) := by
    rw [mul_pow, hz, le_div_iff₀ (by positivity)]
    have : ‖cw (ln t)‖ ^ 2 * (t ^ 2 + 39 / 16) ^ 2 ≤ 1 := by
      have p : 0 ≤ ‖cw (ln t)‖ * (t ^ 2 + 39 / 16) := by positivity
      nlinarith [mul_le_mul hwA hwA p zero_le_one]
    nlinarith [sq_nonneg t, sq_nonneg (‖cw (ln t)‖)]
  have hzw : ‖ln t‖ * ‖cw (ln t)‖ ≤ 1 := by
    have : (‖ln t‖ * ‖cw (ln t)‖) ^ 2 ≤ 1 := hzw2.trans (by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg t])
    nlinarith [mul_nonneg hz0 hw0]
  refine ⟨h1, h2, hzw, hzw2, ?_⟩
  have ht := abs_nonneg t
  have : ‖ln t‖ ^ 2 ≤ (|t| + 5 / 4) ^ 2 := by rw [hz]; nlinarith [sq_abs t]
  nlinarith [sq_nonneg (‖ln t‖ - (|t| + 5 / 4))]

lemma cP_bounds (t : ℝ) : ‖cP2 (ln t)‖ ≤ 53 / (1 + t ^ 2) ∧ ‖cP1 (ln t)‖ ≤ 11 ∧
    ‖cP (ln t)‖ ≤ 4 * (1 + |t|) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cw_facts t
  set z := ln t
  set w := cw z
  have hn := norm_nonneg z
  have hm := norm_nonneg w
  have hT : 0 < 1 + t ^ 2 := by positivity
  have e2 : cP2 z = 15 / 4 * (6 * z * w ^ 2 - 8 * z ^ 3 * w ^ 3) := by
    unfold cP2 cw1 cw2; ring
  have e1 : cP1 z = 1 - 15 / 4 * w + 15 / 2 * (z * w) ^ 2 := by unfold cP1 cw1; ring
  have e0 : cP z = z - 15 / 4 * z * w := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]
    have : ‖6 * z * w ^ 2 - 8 * z ^ 3 * w ^ 3‖ ≤ 6 * (‖z‖ * ‖w‖) * ‖w‖ +
        8 * (‖z‖ * ‖w‖) ^ 2 * (‖z‖ * ‖w‖) := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      simp only [norm_mul, norm_pow, Complex.norm_ofNat]; ring
    have a : 6 * (‖z‖ * ‖w‖) * ‖w‖ ≤ 6 / (1 + t ^ 2) := by
      have := mul_le_mul h3 h1 hm zero_le_one
      rw [div_eq_mul_one_div 6]; nlinarith
    have b : 8 * (‖z‖ * ‖w‖) ^ 2 * (‖z‖ * ‖w‖) ≤ 8 / (1 + t ^ 2) := by
      have := mul_le_mul h4 h3 (by positivity) (by positivity)
      rw [div_eq_mul_one_div 8]; nlinarith
    rw [norm_mul, show ‖(15 / 4 : ℂ)‖ = 15 / 4 by norm_num]
    have : 15 / 4 * (6 / (1 + t ^ 2) + 8 / (1 + t ^ 2)) ≤ 53 / (1 + t ^ 2) := by
      rw [← add_div, mul_div_assoc']; gcongr; norm_num
    nlinarith
  · rw [e1]
    have : ‖1 - 15 / 4 * w + 15 / 2 * (z * w) ^ 2‖ ≤ 1 + 15 / 4 * ‖w‖ +
        15 / 2 * (‖z‖ * ‖w‖) ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_)
      · simp
      · simp [norm_pow]
    have : (‖z‖ * ‖w‖) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hn hm]
    nlinarith
  · rw [e0]
    have : ‖z - 15 / 4 * z * w‖ ≤ ‖z‖ + 15 / 4 * (‖z‖ * ‖w‖) := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      simp; ring
    have : ‖z‖ * ‖w‖ ≤ ‖z‖ * (16 / 39) := mul_le_mul_of_nonneg_left h2 hn
    nlinarith [abs_nonneg t]

lemma norm_cg_ln {K : ℝ} (hK : 1 ≤ K) (t : ℝ) :
    ‖cg K (ln t)‖ ≤ Real.exp (25 / 16) * gG K t := by
  unfold cg
  rw [norm_ksGauss, ln_re, ln_im, gG, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hK0 : 0 < K ^ 2 := by positivity
  have : (5 / 4 : ℝ) ^ 2 / K ^ 2 ≤ 25 / 16 := by
    rw [div_le_iff₀ hK0]; nlinarith
  have e : -(t ^ 2 - (5 / 4 : ℝ) ^ 2) / K ^ 2 = -(t ^ 2) / K ^ 2 + (5 / 4 : ℝ) ^ 2 / K ^ 2 := by
    ring
  rw [e]; linarith

lemma norm_cg1_ln (K t : ℝ) :
    ‖cg1 K (ln t)‖ = 2 / K ^ 2 * ‖ln t‖ * ‖cg K (ln t)‖ := by
  unfold cg1
  rw [norm_mul, norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Complex.norm_ofNat]

lemma norm_cg2_ln (K t : ℝ) :
    ‖cg2 K (ln t)‖ ≤ (4 * ‖ln t‖ ^ 2 / K ^ 4 + 2 / K ^ 2) * ‖cg K (ln t)‖ := by
  unfold cg2
  rw [norm_mul]
  gcongr
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_div, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_ofNat, Complex.norm_ofNat]
  have : |K| ^ 4 = K ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [this, sq_abs]

end Goldbach1745928.V7.Spectral.L6c
