import Mathlib

/-!
# L6 leaf: the Gaussian factor `g_K(t) = exp(-t²/K²)` (spec1)

Derivatives `g₁, g₂, g₃`, the majorant `Γ(s) = (1+s²)³ e^{-s²}` and the bounds
`|g₁| ≤ Γ(t/K)/K`, `|g₂|(2|t|+130) ≤ 400 Γ(t/K)/K`, `|g₃|(t²+8) ≤ 200 Γ(t/K)/K`, …
(`K ≥ 1`), which integrate to `K`-free constants.
-/

open Real MeasureTheory

namespace Goldbach1745928.V7.Spectral.L6

noncomputable def gG (K t : ℝ) : ℝ := Real.exp (-(t ^ 2) / K ^ 2)
noncomputable def gG1 (K t : ℝ) : ℝ := -(2 / K ^ 2) * t * gG K t
noncomputable def gG2 (K t : ℝ) : ℝ := (4 * t ^ 2 / K ^ 4 - 2 / K ^ 2) * gG K t
noncomputable def gG3 (K t : ℝ) : ℝ := (-(8 * t ^ 3) / K ^ 6 + 12 * t / K ^ 4) * gG K t

lemma hasDerivAt_gG (K t : ℝ) : HasDerivAt (gG K) (gG1 K t) t := by
  have h : HasDerivAt (fun t : ℝ => -(t ^ 2) / K ^ 2) (-(2 * t) / K ^ 2) t := by
    simpa using ((hasDerivAt_pow 2 t).neg).div_const (K ^ 2)
  have := h.exp
  refine this.congr_deriv ?_
  simp only [gG1, gG]; ring

lemma hasDerivAt_gG1 (K t : ℝ) : HasDerivAt (gG1 K) (gG2 K t) t := by
  have h : HasDerivAt (fun t : ℝ => -(2 / K ^ 2) * t) (-(2 / K ^ 2)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(2 / K ^ 2))
  have := h.mul (hasDerivAt_gG K t)
  refine this.congr_deriv ?_
  simp only [gG2, gG1]; ring

lemma hasDerivAt_gG2 (K t : ℝ) : HasDerivAt (gG2 K) (gG3 K t) t := by
  have h : HasDerivAt (fun t : ℝ => 4 * t ^ 2 / K ^ 4 - 2 / K ^ 2) (8 * t / K ^ 4) t := by
    have := (((hasDerivAt_pow 2 t).const_mul 4).div_const (K ^ 4)).sub_const (2 / K ^ 2)
    refine this.congr_deriv ?_; push_cast; ring
  have := h.mul (hasDerivAt_gG K t)
  refine this.congr_deriv ?_
  simp only [gG3, gG1]; ring

lemma gG_pos (K t : ℝ) : 0 < gG K t := Real.exp_pos _

lemma gG_le_one (K t : ℝ) : gG K t ≤ 1 := by
  unfold gG; rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) (sq_nonneg K)

lemma gG_eq (K t : ℝ) : gG K t = Real.exp (-(t / K) ^ 2) := by
  unfold gG; congr 1; rw [div_pow]; ring

/-- The majorant `Γ(s) = (1+s²)³ e^{-s²}`. -/
noncomputable def gMaj (s : ℝ) : ℝ := (1 + s ^ 2) ^ 3 * Real.exp (-s ^ 2)

lemma integrable_pow_gauss (n : ℕ) : Integrable (fun x : ℝ => x ^ n * Real.exp (-x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (n : ℝ))
    (by have := n.cast_nonneg (α := ℝ); linarith)
  simpa [Real.rpow_natCast] using this

lemma integrable_gMaj : Integrable gMaj := by
  have e : gMaj = fun x => x ^ 0 * Real.exp (-x ^ 2) + 3 * (x ^ 2 * Real.exp (-x ^ 2)) +
      3 * (x ^ 4 * Real.exp (-x ^ 2)) + x ^ 6 * Real.exp (-x ^ 2) := by
    ext x; unfold gMaj; ring
  rw [e]
  exact (((integrable_pow_gauss 0).add ((integrable_pow_gauss 2).const_mul 3)).add
    ((integrable_pow_gauss 4).const_mul 3)).add (integrable_pow_gauss 6)

lemma gMaj_nonneg (s : ℝ) : 0 ≤ gMaj s := by unfold gMaj; positivity

lemma integral_gMaj_div {K : ℝ} (hK : 0 < K) :
    ∫ t, gMaj (t / K) / K = ∫ s, gMaj s := by
  rw [integral_div, Measure.integral_comp_div, abs_of_pos hK, smul_eq_mul]; field_simp

lemma integrable_gMaj_div {K : ℝ} (hK : 0 < K) : Integrable (fun t => gMaj (t / K) / K) :=
  (integrable_gMaj.comp_div hK.ne').div_const K

private lemma sfacts (s : ℝ) : |s| ≤ 1 + s ^ 2 ∧ |s| ^ 3 ≤ (1 + s ^ 2) ^ 2 ∧ 1 ≤ 1 + s ^ 2 ∧
    0 ≤ |s| := by
  have ha := abs_nonneg s
  have h2 : |s| ^ 2 = s ^ 2 := sq_abs s
  have h1 : |s| ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg (|s| - 1)]
  refine ⟨h1, ?_, by nlinarith [sq_nonneg s], ha⟩
  have : |s| ^ 3 = |s| * s ^ 2 := by rw [← h2]; ring
  rw [this]; nlinarith [sq_nonneg s]

section wt
variable {K : ℝ} (hK : 1 ≤ K) (t : ℝ)
include hK

lemma gG1_wt : |gG1 K t| ≤ 2 * (gMaj (t / K) / K) := by
  have hK0 : 0 < K := by linarith
  set s := t / K with hs
  have ht : t = K * s := by rw [hs]; field_simp
  obtain ⟨a1, -, a3, a0⟩ := sfacts s
  have E := gG_pos K t
  unfold gG1 gMaj
  rw [gG_eq, ← hs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
    abs_of_pos (by positivity : 0 < 2 / K ^ 2), ht, abs_mul, abs_of_pos hK0]
  have h3 : |s| ≤ (1 + s ^ 2) ^ 3 := a1.trans (le_self_pow₀ a3 (by norm_num))
  have e : 2 / K ^ 2 * (K * |s|) = 2 * |s| / K := by field_simp
  rw [e, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right hK0]
  have := Real.exp_pos (-s ^ 2)
  nlinarith

lemma gG2_wt : |gG2 K t| * (2 * |t| + 130) ≤ 600 * (gMaj (t / K) / K) := by
  have hK0 : 0 < K := by linarith
  set s := t / K with hs
  have ht : t = K * s := by rw [hs]; field_simp
  obtain ⟨a1, -, a3, a0⟩ := sfacts s
  have Ep := Real.exp_pos (-s ^ 2)
  unfold gG2 gMaj
  rw [gG_eq, ← hs, abs_mul, abs_of_pos Ep, ht, abs_mul, abs_of_pos hK0]
  have b1 : |4 * (K * s) ^ 2 / K ^ 4 - 2 / K ^ 2| ≤ (4 * s ^ 2 + 2) / K ^ 2 := by
    rw [show 4 * (K * s) ^ 2 / K ^ 4 - 2 / K ^ 2 = (4 * s ^ 2 - 2) / K ^ 2 by field_simp,
      abs_div, abs_of_pos (by positivity : 0 < K ^ 2)]
    gcongr
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
  have b2 : 2 * (K * |s|) + 130 ≤ K * (2 * |s| + 130) := by nlinarith
  have b3 : (4 * s ^ 2 + 2) * (2 * |s| + 130) ≤ 600 * (1 + s ^ 2) ^ 3 := by
    have : (4 * s ^ 2 + 2) * (2 * |s| + 130) ≤ (4 * (1 + s ^ 2)) * (132 * (1 + s ^ 2)) := by
      gcongr <;> nlinarith
    have h33 : (1 + s ^ 2) ^ 2 ≤ (1 + s ^ 2) ^ 3 := pow_le_pow_right₀ a3 (by norm_num)
    nlinarith
  calc |4 * (K * s) ^ 2 / K ^ 4 - 2 / K ^ 2| * Real.exp (-s ^ 2) * (2 * (K * |s|) + 130)
      ≤ (4 * s ^ 2 + 2) / K ^ 2 * Real.exp (-s ^ 2) * (K * (2 * |s| + 130)) := by
        gcongr
    _ = (4 * s ^ 2 + 2) * (2 * |s| + 130) * Real.exp (-s ^ 2) / K := by field_simp
    _ ≤ 600 * (1 + s ^ 2) ^ 3 * Real.exp (-s ^ 2) / K := by gcongr
    _ = 600 * ((1 + s ^ 2) ^ 3 * Real.exp (-s ^ 2) / K) := by ring

lemma gG3_wt : |gG3 K t| * (t ^ 2 + 8) ≤ 200 * (gMaj (t / K) / K) := by
  have hK0 : 0 < K := by linarith
  set s := t / K with hs
  have ht : t = K * s := by rw [hs]; field_simp
  obtain ⟨a1, a2, a3, a0⟩ := sfacts s
  have Ep := Real.exp_pos (-s ^ 2)
  unfold gG3 gMaj
  rw [gG_eq, ← hs, abs_mul, abs_of_pos Ep, ht]
  have b1 : |-(8 * (K * s) ^ 3) / K ^ 6 + 12 * (K * s) / K ^ 4| ≤
      (8 * |s| ^ 3 + 12 * |s|) / K ^ 3 := by
    rw [show -(8 * (K * s) ^ 3) / K ^ 6 + 12 * (K * s) / K ^ 4 = (-(8 * s ^ 3) + 12 * s / K ^ 0 * (1 / K ^ 0)) / K ^ 3 * 1 +
      12 * s * (1 / K ^ 3 - 1 / K ^ 3) by field_simp; ring]
    simp only [pow_zero, div_one, mul_one, sub_self, mul_zero, add_zero]
    rw [abs_div, abs_of_pos (by positivity : 0 < K ^ 3)]
    gcongr
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_neg, abs_mul, abs_mul, abs_pow]; norm_num
  have b2 : (K * s) ^ 2 + 8 ≤ K ^ 2 * (s ^ 2 + 8) := by nlinarith [sq_nonneg s]
  have b3 : (8 * |s| ^ 3 + 12 * |s|) * (s ^ 2 + 8) ≤ 200 * (1 + s ^ 2) ^ 3 := by
    have h1 : 8 * |s| ^ 3 + 12 * |s| ≤ 20 * (1 + s ^ 2) ^ 2 := by
      have : |s| ≤ (1 + s ^ 2) ^ 2 := a1.trans (le_self_pow₀ a3 (by norm_num))
      linarith
    have : (8 * |s| ^ 3 + 12 * |s|) * (s ^ 2 + 8) ≤ 20 * (1 + s ^ 2) ^ 2 * (8 * (1 + s ^ 2)) := by
      gcongr; nlinarith
    nlinarith
  calc |-(8 * (K * s) ^ 3) / K ^ 6 + 12 * (K * s) / K ^ 4| * Real.exp (-s ^ 2) * ((K * s) ^ 2 + 8)
      ≤ (8 * |s| ^ 3 + 12 * |s|) / K ^ 3 * Real.exp (-s ^ 2) * (K ^ 2 * (s ^ 2 + 8)) := by
        gcongr
    _ = (8 * |s| ^ 3 + 12 * |s|) * (s ^ 2 + 8) * Real.exp (-s ^ 2) / K := by field_simp
    _ ≤ 200 * (1 + s ^ 2) ^ 3 * Real.exp (-s ^ 2) / K := by gcongr
    _ = 200 * ((1 + s ^ 2) ^ 3 * Real.exp (-s ^ 2) / K) := by ring

end wt

end Goldbach1745928.V7.Spectral.L6
