import Mathlib

/-!
# Lemma 9.2: the smooth level weight (owner: spec2)

A smooth `g : ℝ → ℝ`, `0 ≤ g ≤ 1`, `g = 1` on `[0,3]`, `g = 0` outside `(-1,4)`.
Used as `W(q) = g(log(q/Q))`, which is `1` on the levels `Q < q ≤ 16Q`.
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral

theorem level_weight : ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
    (∀ u, 0 ≤ g u ∧ g u ≤ 1) ∧ (∀ u, 0 ≤ u → u ≤ 3 → g u = 1) ∧
    (∀ u, g u ≠ 0 → -1 < u ∧ u < 4) := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨3 / 2, 5 / 2, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, fun u => ⟨f.nonneg, f.le_one⟩, ?_, ?_⟩
  · intro u h0 h3
    apply f.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    change u ∈ Set.Icc (3 / 2 - 3 / 2 : ℝ) (3 / 2 + 3 / 2)
    constructor <;> linarith
  · intro u hu
    have : u ∈ Function.support f := hu
    rw [f.support_eq, Real.ball_eq_Ioo] at this
    change u ∈ Set.Ioo (3 / 2 - 5 / 2 : ℝ) (3 / 2 + 5 / 2) at this
    obtain ⟨a, b⟩ := this
    constructor <;> linarith

end Goldbach1745928.V7.Spectral
