import Goldbach1745928.V7.Spectral.LargeSieveConjLS
import Goldbach1745928.V7.Spectral.LargeSieveCusp

/-!
# Entries of `σ⁻¹Γ₀(q)σ` at Lichtman's cusps (owner: spec1)

For `σ = 1` and for `σ = σ_{1/s}` of `Γ₀(rs)`:
`σ⁻¹ (A B; C D) σ = (A + sB, B/r; r(C + s(D-A) - s²B), D - sB)`, so the diagonal entries are
integers and the lower-left entry lies in `rsℤ`.
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral

lemma ent_sigmaInv_conj (r s : ℕ) (hr : 0 < r) (X : SL2R) :
    ent ((sigmaCusp r s)⁻¹ * X * sigmaCusp r s) 0 0 = ent X 0 0 + s * ent X 0 1 ∧
    ent ((sigmaCusp r s)⁻¹ * X * sigmaCusp r s) 1 0 =
      r * (ent X 1 0 + s * (ent X 1 1 - ent X 0 0) - s ^ 2 * ent X 0 1) ∧
    ent ((sigmaCusp r s)⁻¹ * X * sigmaCusp r s) 1 1 = ent X 1 1 - s * ent X 0 1 := by
  have hsr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (by positivity)
  have hne : Real.sqrt (r:ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hr)
  unfold ent
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    coe_sigmaCusp r s hr, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring_nf ; simp ; ring_nf

/-- Diagonal entries of `σ⁻¹Γ₀(q)σ` are integers. -/
def DiagInt (q : ℕ) (σ : SL2R) : Prop :=
  ∀ X : SL2R, InGamma0 q X → (∃ z : ℤ, ent (σ⁻¹ * X * σ) 0 0 = z) ∧
    ∃ z : ℤ, ent (σ⁻¹ * X * σ) 1 1 = z

lemma lowerLeftDvd_one (q : ℕ) : LowerLeftDvd q 1 := by
  rintro X ⟨M, hM, ⟨z, hz⟩⟩
  exact ⟨z, by rw [ent_one_conj, hM, hz]; push_cast; ring⟩

lemma diagInt_one (q : ℕ) : DiagInt q 1 := by
  rintro X ⟨M, hM, -⟩
  exact ⟨⟨M 0 0, by rw [ent_one_conj, hM]⟩, ⟨M 1 1, by rw [ent_one_conj, hM]⟩⟩

lemma lowerLeftDvd_sigmaCusp (r s : ℕ) (hr : 0 < r) : LowerLeftDvd (r * s) (sigmaCusp r s) := by
  rintro X ⟨M, hM, ⟨z, hz⟩⟩
  obtain ⟨-, e10, -⟩ := ent_sigmaInv_conj r s hr X
  refine ⟨r * z + M 1 1 - M 0 0 - s * M 0 1, ?_⟩
  rw [e10, hM, hM, hM, hM, hz]; push_cast; ring

lemma diagInt_sigmaCusp (r s : ℕ) (hr : 0 < r) : DiagInt (r * s) (sigmaCusp r s) := by
  rintro X ⟨M, hM, -⟩
  obtain ⟨e00, -, e11⟩ := ent_sigmaInv_conj r s hr X
  exact ⟨⟨M 0 0 + s * M 0 1, by rw [e00, hM, hM]; push_cast; ring⟩,
    ⟨M 1 1 - s * M 0 1, by rw [e11, hM, hM]; push_cast; ring⟩⟩

/-- Lichtman's cusps: scaling matrix, lower-left entries in `qℤ`, integral diagonal. -/
lemma lichtmanCusp_props {q : ℕ} {σ : SL2R} {μ : ℝ} (h : LichtmanCusp q σ μ) :
    1 ≤ q ∧ IsScalingMatrix q σ ∧ LowerLeftDvd q σ ∧ DiagInt q σ := by
  cases h with
  | infty q hq => exact ⟨hq, isScalingMatrix_one q, lowerLeftDvd_one q, diagInt_one q⟩
  | invS r s hr hs hrs =>
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      isScalingMatrix_sigmaCusp r s hr hrs, lowerLeftDvd_sigmaCusp r s hr,
      diagInt_sigmaCusp r s hr⟩

end Goldbach1745928.V7.Spectral
