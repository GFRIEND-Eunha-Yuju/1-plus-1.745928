import Goldbach1745928.V7.Spectral.Statements

/-!
# Spectral layer: geometric leaves (owner: yuju)

Concrete facts about `Γ₀(q) ⊂ SL₂(ℝ)`, scaling matrices and Kloosterman sums used in
the proof of `LichtmanThm18Q1`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

lemma ent_det (g : SL2R) : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
  have := g.2
  rw [Matrix.det_fin_two] at this
  simpa [ent] using this

/-- The identity is a scaling matrix of the cusp `∞` of `Γ₀(q)`. -/
theorem isScalingMatrix_one (q : ℕ) : IsScalingMatrix q 1 := by
  intro g
  simp only [one_mul, inv_one, mul_one]
  constructor
  · rintro ⟨h10, M, hM, -⟩
    have hdet := ent_det g
    rw [h10, mul_zero, sub_zero, hM 0 0, hM 1 1] at hdet
    have hZ : M 0 0 * M 1 1 = 1 := by exact_mod_cast hdet
    refine ⟨M 0 1, h10, hM 0 1, ?_⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hZ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; rw [hM 0 0, hM 1 1, h0, h1]; simp
    · right; rw [hM 0 0, hM 1 1, h0, h1]; simp
  · rintro ⟨b, h10, hb, hpm⟩
    refine ⟨h10, ?_⟩
    rcases hpm with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨!![1, b; 0, 1], ?_, by simp⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1, hb, h10]
    · refine ⟨!![-1, b; 0, -1], ?_, by simp⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1, hb, h10]

end Goldbach1745928.V7.Spectral
