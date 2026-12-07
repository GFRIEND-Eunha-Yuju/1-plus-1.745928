import Goldbach1745928.V7.Spectral.LargeSieveHCx3

/-!
# L6''d: majorants and integrability of `G, G', G''` along the line `Im z = 5/4`
-/

noncomputable section

open Complex Real MeasureTheory

namespace Goldbach1745928.V7.Spectral.L6c

open L6

/-- `t ↦ G(t + 5i/4)`. -/
def gl (K t : ℝ) : ℂ := cG0 K (ln t)

lemma cE_pos : 0 < cE := Real.exp_pos _

def CG2 : ℝ := 9 * (11 + 32 * π) + 72

section wt
variable {K : ℝ} (hK : 1 ≤ K) (t : ℝ)
include hK

lemma cG2_le : ‖cG2 K (ln t)‖ ≤ cE * (CF2 / (1 + t ^ 2)) + cE * CG2 * (gMaj (t / K) / K) := by
  obtain ⟨f0, f1, f2⟩ := cF_bounds t
  obtain ⟨-, -, -, -, hz⟩ := cw_facts t
  have hg := norm_cg_ln hK t
  have hg1 := norm_cg1_ln K t
  have hg2 := norm_cg2_ln K t
  have w2 := wg2 hK t
  have w1 := wg1 hK t
  have hE := cE_pos
  have hG := (gG_pos K t).le
  have hG1 := gG_le_one K t
  have hK0 : 0 < K := by linarith
  have hpi := Real.pi_pos
  have hq : 0 < 1 + t ^ 2 := by positivity
  have hzn := norm_nonneg (ln t)
  have hz2 := norm_ln_sq t
  unfold cE at hE ⊢
  unfold cG2 CG2
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  have a : ‖cF2 (ln t)‖ * ‖cg K (ln t)‖ ≤ CF2 / (1 + t ^ 2) * Real.exp (25 / 16) := by
    refine mul_le_mul f2 (hg.trans ?_) (norm_nonneg _) (by unfold CF2; positivity)
    nlinarith
  have b : 2 * ‖cF1 (ln t)‖ * ‖cg1 K (ln t)‖ ≤
      2 * (11 + 32 * π) * (Real.exp (25 / 16) * (9 / 2 * (gMaj (t / K) / K))) := by
    refine mul_le_mul (by linarith) ?_ (norm_nonneg _) (by positivity)
    rw [hg1]
    calc 2 / K ^ 2 * ‖ln t‖ * ‖cg K (ln t)‖ ≤ 2 / K ^ 2 * (|t| + 5 / 4) *
          (Real.exp (25 / 16) * gG K t) := by gcongr
      _ = Real.exp (25 / 16) * (2 / K ^ 2 * (|t| + 5 / 4) * gG K t) := by ring
      _ ≤ _ := by gcongr
  have c : ‖cF0 (ln t)‖ * ‖cg2 K (ln t)‖ ≤ 4 * (Real.exp (25 / 16) * (18 * (gMaj (t / K) / K))) := by
    calc ‖cF0 (ln t)‖ * ‖cg2 K (ln t)‖ ≤ 4 * (1 + |t|) *
          ((4 * ‖ln t‖ ^ 2 / K ^ 4 + 2 / K ^ 2) * (Real.exp (25 / 16) * gG K t)) := by
          refine mul_le_mul f0 (hg2.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
      _ = 4 * (Real.exp (25 / 16) * ((1 + |t|) * (4 * (t ^ 2 + 25 / 16) / K ^ 4 + 2 / K ^ 2) *
          gG K t)) := by rw [hz2]; ring
      _ ≤ _ := by gcongr
  have : Real.exp (25 / 16) * (CF2 / (1 + t ^ 2)) +
      Real.exp (25 / 16) * (9 * (11 + 32 * π) + 72) * (gMaj (t / K) / K) =
      CF2 / (1 + t ^ 2) * Real.exp (25 / 16) +
      2 * (11 + 32 * π) * (Real.exp (25 / 16) * (9 / 2 * (gMaj (t / K) / K))) +
      4 * (Real.exp (25 / 16) * (18 * (gMaj (t / K) / K))) := by ring
  rw [this]
  linarith

lemma cG1_le : ‖cG1 K (ln t)‖ ≤ cE * (21 + 32 * π) * (4 * K ^ 2 * gMaj (t / K)) := by
  obtain ⟨f0, f1, -⟩ := cF_bounds t
  obtain ⟨-, -, -, -, hz⟩ := cw_facts t
  have hg := norm_cg_ln hK t
  have hg1 := norm_cg1_ln K t
  have w0 := wg0 hK t
  have hE := cE_pos
  have hG := (gG_pos K t).le
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have ht := abs_nonneg t
  have hpi := Real.pi_pos
  unfold cE at hE ⊢
  unfold cG1
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hg1]
  have h1 : (1 : ℝ) ≤ (1 + |t|) ^ 2 := one_le_pow₀ (by linarith)
  have a : ‖cF1 (ln t)‖ * ‖cg K (ln t)‖ ≤
      (11 + 32 * π) * (Real.exp (25 / 16) * ((1 + |t|) ^ 2 * gG K t)) := by
    refine mul_le_mul f1 (hg.trans ?_) (norm_nonneg _) (by positivity)
    gcongr; nlinarith
  have b : ‖cF0 (ln t)‖ * (2 / K ^ 2 * ‖ln t‖ * ‖cg K (ln t)‖) ≤
      10 * (Real.exp (25 / 16) * ((1 + |t|) ^ 2 * gG K t)) := by
    have k2 : 2 / K ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    calc ‖cF0 (ln t)‖ * (2 / K ^ 2 * ‖ln t‖ * ‖cg K (ln t)‖) ≤
        4 * (1 + |t|) * (2 * (5 / 4 * (1 + |t|)) * (Real.exp (25 / 16) * gG K t)) := by
          refine mul_le_mul f0 ?_ (by positivity) (by positivity)
          gcongr; linarith
      _ = _ := by ring
  have : (11 + 32 * π) * (Real.exp (25 / 16) * ((1 + |t|) ^ 2 * gG K t)) +
      10 * (Real.exp (25 / 16) * ((1 + |t|) ^ 2 * gG K t)) ≤
      Real.exp (25 / 16) * (21 + 32 * π) * (4 * K ^ 2 * gMaj (t / K)) := by
    have : (11 + 32 * π) * (Real.exp (25 / 16) * ((1 + |t|) ^ 2 * gG K t)) +
      10 * (Real.exp (25 / 16) * ((1 + |t|) ^ 2 * gG K t)) =
        Real.exp (25 / 16) * (21 + 32 * π) * ((1 + |t|) ^ 2 * gG K t) := by ring
    rw [this]; gcongr
  linarith

lemma cG0_le : ‖cG0 K (ln t)‖ ≤ cE * (16 * K ^ 2 * gMaj (t / K)) := by
  obtain ⟨f0, -, -⟩ := cF_bounds t
  have hg := norm_cg_ln hK t
  have w0 := wg0 hK t
  have hE := cE_pos
  have hG := (gG_pos K t).le
  have ht := abs_nonneg t
  unfold cE at hE ⊢
  unfold cG0
  rw [norm_mul]
  have h1 : 1 + |t| ≤ (1 + |t|) ^ 2 := by nlinarith
  calc ‖cF0 (ln t)‖ * ‖cg K (ln t)‖ ≤ 4 * (1 + |t|) * (Real.exp (25 / 16) * gG K t) :=
        mul_le_mul f0 hg (norm_nonneg _) (by positivity)
    _ ≤ 4 * (1 + |t|) ^ 2 * (Real.exp (25 / 16) * gG K t) := by gcongr
    _ = 4 * Real.exp (25 / 16) * ((1 + |t|) ^ 2 * gG K t) := by ring
    _ ≤ 4 * Real.exp (25 / 16) * (4 * K ^ 2 * gMaj (t / K)) := by gcongr
    _ = _ := by ring

end wt

end Goldbach1745928.V7.Spectral.L6c
