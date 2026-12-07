import Goldbach1745928.V7.Spectral.LargeSieveHCx2

/-!
# L6''c: majorants for `G, G', G''` on the line `Im z = 5/4`

`‖G''(t + 5i/4)‖ ≤ E (CF2/(1+t²) + C1 gMaj(t/K)/K)`, uniformly in `K ≥ 1`.
-/

noncomputable section

open Complex Real MeasureTheory

namespace Goldbach1745928.V7.Spectral.L6c

open L6

/-- `E = e^{25/16}`. -/
def cE : ℝ := Real.exp (25 / 16)
def CF2 : ℝ := 53 + 176 * π + 64 * π ^ 2

lemma cF_bounds (t : ℝ) : ‖cF0 (ln t)‖ ≤ 4 * (1 + |t|) ∧ ‖cF1 (ln t)‖ ≤ 11 + 32 * π ∧
    ‖cF2 (ln t)‖ ≤ CF2 / (1 + t ^ 2) := by
  obtain ⟨p2, p1, p0⟩ := cP_bounds t
  have hT := norm_cT_ln t
  have hS := norm_cS_ln t
  have s0 := tS_le_inv t (k := 0) (by norm_num)
  have s1 := tS_le_inv t (k := 1) (by norm_num)
  simp only [pow_zero, one_mul, pow_one] at s0 s1
  have hS0 := tS_nonneg t
  have ht := abs_nonneg t
  have hq : 0 < 1 + t ^ 2 := by positivity
  have hq1 : 4 / (1 + t ^ 2) ≤ 4 := by
    rw [div_le_iff₀ hq]; nlinarith [sq_nonneg t]
  have hpi := Real.pi_pos
  have nS : ‖(π : ℂ) * cS (ln t)‖ ≤ π * (2 * tS t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
    exact mul_le_mul_of_nonneg_left hS hpi.le
  refine ⟨?_, ?_, ?_⟩
  · unfold cF0; rw [norm_mul, hT, mul_one]; exact p0
  · unfold cF1
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hT, mul_one]
    have : ‖cP (ln t)‖ * ‖(π : ℂ) * cS (ln t)‖ ≤ 4 * (1 + |t|) * (π * (2 * tS t)) :=
      mul_le_mul p0 nS (norm_nonneg _) (by positivity)
    nlinarith
  · unfold cF2
    have a : ‖cP2 (ln t) * cT (ln t)‖ ≤ 53 / (1 + t ^ 2) := by rw [norm_mul, hT, mul_one]; exact p2
    have b : ‖2 * cP1 (ln t) * (π * cS (ln t))‖ ≤ 2 * 11 * (π * (2 * tS t)) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul (by linarith) nS (norm_nonneg _) (by norm_num)
    have c : ‖cP (ln t) * (π * (-2 * cT (ln t) * (π * cS (ln t))))‖ ≤
        4 * (1 + |t|) * (π * (2 * (π * (2 * tS t)))) := by
      rw [norm_mul]
      refine mul_le_mul p0 ?_ (norm_nonneg _) (by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi, norm_mul, norm_mul,
        hT, norm_neg, Complex.norm_ofNat, mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left nS (by norm_num)) hpi.le
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have e : CF2 / (1 + t ^ 2) = 53 / (1 + t ^ 2) + 44 * π * (4 / (1 + t ^ 2)) +
        16 * π ^ 2 * (4 / (1 + t ^ 2)) := by unfold CF2; ring
    rw [e]
    have : 2 * 11 * (π * (2 * tS t)) ≤ 44 * π * (4 / (1 + t ^ 2)) := by nlinarith
    have : 4 * (1 + |t|) * (π * (2 * (π * (2 * tS t)))) ≤ 16 * π ^ 2 * (4 / (1 + t ^ 2)) := by
      have : 4 * (1 + |t|) * (π * (2 * (π * (2 * tS t)))) = 16 * π ^ 2 * ((1 + |t|) * tS t) := by
        ring
      rw [this]; gcongr
    linarith

section wt
variable {K : ℝ} (hK : 1 ≤ K) (t : ℝ)
include hK

lemma wg2 : (1 + |t|) * (4 * (t ^ 2 + 25 / 16) / K ^ 4 + 2 / K ^ 2) * gG K t ≤
    18 * (gMaj (t / K) / K) := by
  have hK0 : 0 < K := by linarith
  set s := t / K with hs
  have ht : t = K * s := by rw [hs]; field_simp
  rw [gG_eq, ← hs, ht, abs_mul, abs_of_pos hK0]
  unfold gMaj
  have Ep := Real.exp_pos (-s ^ 2)
  have a0 := abs_nonneg s
  have a1 : |s| ≤ 1 + s ^ 2 := by nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
  have a3 : (1 : ℝ) ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  have h1 : 1 + K * |s| ≤ K * (1 + |s|) := by nlinarith
  have h2 : 4 * ((K * s) ^ 2 + 25 / 16) / K ^ 4 + 2 / K ^ 2 ≤ (4 * s ^ 2 + 9) / K ^ 2 := by
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have : K ^ 4 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
    nlinarith [this, pow_pos hK0 4, sq_nonneg s]
  have h3 : (1 + |s|) * (4 * s ^ 2 + 9) ≤ 18 * (1 + s ^ 2) ^ 3 := by
    have : (1 + s ^ 2) ≤ (1 + s ^ 2) ^ 3 := le_self_pow₀ a3 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left a1 (by positivity : (0:ℝ) ≤ 1 + s ^ 2)]
  calc (1 + K * |s|) * (4 * ((K * s) ^ 2 + 25 / 16) / K ^ 4 + 2 / K ^ 2) * Real.exp (-s ^ 2)
      ≤ K * (1 + |s|) * ((4 * s ^ 2 + 9) / K ^ 2) * Real.exp (-s ^ 2) := by gcongr
    _ = (1 + |s|) * (4 * s ^ 2 + 9) * Real.exp (-s ^ 2) / K := by field_simp
    _ ≤ 18 * (1 + s ^ 2) ^ 3 * Real.exp (-s ^ 2) / K := by gcongr
    _ = _ := by ring

lemma wg1 : 2 / K ^ 2 * (|t| + 5 / 4) * gG K t ≤ 9 / 2 * (gMaj (t / K) / K) := by
  have hK0 : 0 < K := by linarith
  have g1 := gG1_wt hK t
  have hg := gG_le_gMaj (K := K) t
  have e : |gG1 K t| = 2 / K ^ 2 * |t| * gG K t := by
    unfold gG1
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / K ^ 2),
      abs_of_pos (gG_pos K t)]
  have hK2 : 2 / K ^ 2 * (5 / 4) ≤ 5 / 2 / K := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hK0]; nlinarith
  have hgp := (gG_pos K t).le
  calc 2 / K ^ 2 * (|t| + 5 / 4) * gG K t = |gG1 K t| + 2 / K ^ 2 * (5 / 4) * gG K t := by
        rw [e]; ring
    _ ≤ 2 * (gMaj (t / K) / K) + 5 / 2 / K * gMaj (t / K) := by gcongr
    _ = _ := by ring

lemma wg0 : (1 + |t|) ^ 2 * gG K t ≤ 4 * K ^ 2 * gMaj (t / K) := by
  have hK0 : 0 < K := by linarith
  set s := t / K with hs
  have ht : t = K * s := by rw [hs]; field_simp
  rw [gG_eq, ← hs, ht, abs_mul, abs_of_pos hK0]
  unfold gMaj
  have a0 := abs_nonneg s
  have a3 : (1 : ℝ) ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  have h1 : (1 + K * |s|) ^ 2 ≤ K ^ 2 * (2 * (1 + s ^ 2)) := by
    nlinarith [sq_abs s, sq_nonneg (1 - |s|), sq_nonneg (K - 1), mul_nonneg a0 hK0.le]
  have h3 : 2 * (1 + s ^ 2) ≤ 4 * (1 + s ^ 2) ^ 3 := by
    nlinarith [le_self_pow₀ a3 (by norm_num : 3 ≠ 0)]
  calc (1 + K * |s|) ^ 2 * Real.exp (-s ^ 2) ≤ K ^ 2 * (2 * (1 + s ^ 2)) * Real.exp (-s ^ 2) := by
        gcongr
    _ ≤ K ^ 2 * (4 * (1 + s ^ 2) ^ 3) * Real.exp (-s ^ 2) := by gcongr
    _ = _ := by ring

end wt

end Goldbach1745928.V7.Spectral.L6c
