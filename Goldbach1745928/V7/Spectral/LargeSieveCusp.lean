import Goldbach1745928.V7.Spectral.Geometry

/-!
# `σ_{1/s}` is a scaling matrix of the cusp `1/s` of `Γ₀(rs)` (owner: spec1)

`σ g σ⁻¹` for `g = (a b; 0 d)` is `(a - srb, rb; s(a-d) - s²rb, srb + d)`; integrality forces
`a = d = ±1`, and `rs ∣ s²rb·(1/r)…` reduces to `r ∣ rb·s`, hence `b ∈ ℤ` by `(r,s) = 1`.
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral
lemma coe_sigmaCusp (r s : ℕ) (hr : 0 < r) :
    ((sigmaCusp r s : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.sqrt r, 0; (s : ℝ) * Real.sqrt r, 1 / Real.sqrt r] := by
  simp [sigmaCusp, hr]

lemma ent_conj_sigmaCusp (r s : ℕ) (hr : 0 < r) (g : SL2R) (h10 : ent g 1 0 = 0) :
    ent (sigmaCusp r s * g * (sigmaCusp r s)⁻¹) 0 0 = ent g 0 0 - s * r * ent g 0 1 ∧
    ent (sigmaCusp r s * g * (sigmaCusp r s)⁻¹) 0 1 = r * ent g 0 1 ∧
    ent (sigmaCusp r s * g * (sigmaCusp r s)⁻¹) 1 0 =
      s * (ent g 0 0 - ent g 1 1) - s ^ 2 * r * ent g 0 1 ∧
    ent (sigmaCusp r s * g * (sigmaCusp r s)⁻¹) 1 1 = s * r * ent g 0 1 + ent g 1 1 := by
  have hsr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (by positivity)
  have hne : Real.sqrt (r:ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hr)
  unfold ent at *
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    coe_sigmaCusp r s hr, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two]
  simp [h10]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> simp <;> ring_nf

/-- The DI scaling matrix `sigmaCusp r s` of the cusp `1/s` of `Γ₀(rs)`, `(r,s) = 1`. -/
theorem isScalingMatrix_sigmaCusp (r s : ℕ) (hr : 1 ≤ r) (hrs : Nat.Coprime r s) :
    IsScalingMatrix (r * s) (sigmaCusp r s) := by
  have hr0 : 0 < r := hr
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
  intro g
  constructor
  · rintro ⟨h10, M, hM, hdvd⟩
    obtain ⟨e00, e01, e10, e11⟩ := ent_conj_sigmaCusp r s hr0 g h10
    have hdet := ent_det g
    rw [h10, mul_zero, sub_zero] at hdet
    have ha : ent g 0 0 = ((M 0 0 + s * M 0 1 : ℤ) : ℝ) := by
      push_cast; rw [← hM 0 0, ← hM 0 1, e00, e01]; ring
    have hd : ent g 1 1 = ((M 1 1 - s * M 0 1 : ℤ) : ℝ) := by
      push_cast; rw [← hM 1 1, ← hM 0 1, e11, e01]; ring
    have hZ : (M 0 0 + s * M 0 1) * (M 1 1 - s * M 0 1) = 1 := by
      have : ((M 0 0 + s * M 0 1 : ℤ) : ℝ) * ((M 1 1 - s * M 0 1 : ℤ) : ℝ) = 1 := by
        rw [← ha, ← hd]; exact hdet
      exact_mod_cast this
    have hpm := Int.eq_one_or_neg_one_of_mul_eq_one' hZ
    have had : ent g 0 0 = ent g 1 1 := by
      rw [ha, hd]; rcases hpm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    -- lower-left entry: `M 1 0 = -s² M 0 1`
    have h10M : M 1 0 = -((s : ℤ) * s * M 0 1) := by
      have : ((M 1 0 : ℤ) : ℝ) = ((-((s : ℤ) * s * M 0 1) : ℤ) : ℝ) := by
        rw [← hM 1 0, e10, had]; push_cast; rw [← hM 0 1, e01]; ring
      exact_mod_cast this
    rw [h10M] at hdvd
    have hdvd' : (r : ℤ) ∣ s * M 0 1 := by
      have h1 : ((r : ℤ) * s) ∣ (s : ℤ) * (s * M 0 1) := by
        rw [show (s : ℤ) * (s * M 0 1) = -(-((s : ℤ) * s * M 0 1)) by ring]
        exact (dvd_neg.mpr (by exact_mod_cast hdvd))
      rcases Nat.eq_zero_or_pos s with hs0 | hs0
      · subst hs0; simp
      · rw [mul_comm (r : ℤ)] at h1
        exact (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hs0.ne') h1)
    have hrk : (r : ℤ) ∣ M 0 1 :=
      Int.dvd_of_dvd_mul_right_of_gcd_one hdvd' (by
        rw [Int.gcd_natCast_natCast]; exact hrs)
    obtain ⟨k, hk⟩ := hrk
    refine ⟨k, h10, ?_, ?_⟩
    · have : (r : ℝ) * ent g 0 1 = (r : ℝ) * k := by
        rw [← e01, hM 0 1, hk]; push_cast; ring
      exact mul_left_cancel₀ hrR this
    · rcases hpm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [ha, hd, h1, h2]; simp
      · right; rw [ha, hd, h1, h2]; simp
  · rintro ⟨b, h10, hb, hpm⟩
    refine ⟨h10, ?_⟩
    obtain ⟨e00, e01, e10, e11⟩ := ent_conj_sigmaCusp r s hr0 g h10
    have had : ent g 0 0 = ent g 1 1 := by
      rcases hpm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    obtain ⟨A, hA⟩ : ∃ A : ℤ, ent g 0 0 = A := by
      rcases hpm with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨-1, by simp [h1]⟩
    refine ⟨!![A - s * r * b, r * b; -((s : ℤ) * s * r * b), s * r * b + A], ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · simp [e00, hA, hb]
      · simp [e01, hb]
      · simp [e10, had, hb]; try ring_nf
        try simp
      · simp [e11, ← had, hA, hb]; try ring
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      exact ⟨-(s * b), by ring⟩

end Goldbach1745928.V7.Spectral
