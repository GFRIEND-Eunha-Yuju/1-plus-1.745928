import Goldbach1745928.V7.Spectral.Geometry

/-!
# Exceptional spectrum: geometric leaves (owner: spec2)

DI Lemma 2.4 in the form used by Lichtman's proof of Theorem 9.1: for the cusps of
`LichtmanCusp` every modulus `γ` of `σ⁻¹ Γ₀(q) σ` satisfies `γ ≥ 1/μ`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

lemma ent_mul (g h : SL2R) (i j : Fin 2) :
    ent (g * h) i j = ent g i 0 * ent h 0 j + ent g i 1 * ent h 1 j := by
  simp [ent, Matrix.mul_apply, Fin.sum_univ_two]

lemma ent_inv (g : SL2R) :
    ent g⁻¹ 0 0 = ent g 1 1 ∧ ent g⁻¹ 0 1 = -ent g 0 1 ∧
      ent g⁻¹ 1 0 = -ent g 1 0 ∧ ent g⁻¹ 1 1 = ent g 0 0 := by
  simp [ent, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma ent_one (i j : Fin 2) : ent (1 : SL2R) i j = if i = j then 1 else 0 := by
  simp [ent, Matrix.one_apply]

/-- Lower-left entry of `σ_{1/s}⁻¹ h σ_{1/s}`. -/
lemma ent_sigmaCusp_conj (r s : ℕ) (hr : 0 < r) (h : SL2R) :
    ent ((sigmaCusp r s)⁻¹ * h * sigmaCusp r s) 1 0 =
      r * (ent h 1 0 + s * (ent h 1 1 - ent h 0 0) - (s : ℝ) ^ 2 * ent h 0 1) := by
  obtain ⟨i00, i01, i10, i11⟩ := ent_inv (sigmaCusp r s)
  have hs : ∀ i j, ent (sigmaCusp r s) i j =
      (!![Real.sqrt r, 0; (s : ℝ) * Real.sqrt r, 1 / Real.sqrt r] : Matrix (Fin 2) (Fin 2) ℝ)
        i j := by
    intro i j; simp [sigmaCusp, hr, ent]
  simp only [ent_mul, i10, i11, hs]
  simp
  have h0 : Real.sqrt (r : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hr)
  have h1 : Real.sqrt (r : ℝ) ^ 2 = r := Real.sq_sqrt (by positivity)
  field_simp
  linear_combination (ent h 1 0 + s * ent h 1 1 - s * ent h 0 0 - s ^ 2 * ent h 0 1) * h1

/-- DI Lemma 2.4 for the cusps of `LichtmanCusp`: moduli of `σ⁻¹Γ₀(q)σ` are `≥ 1/μ`. -/
theorem modulus_ge_inv_mu {q : ℕ} {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ)
    {γ : ℝ} (hγ : γ ∈ modulusSet q σ σ) : 1 / μ ≤ γ := by
  obtain ⟨hpos, h, ⟨M, hM, hdiv⟩, hent⟩ := hγ
  cases hc with
  | infty q hq =>
    simp only [inv_one, one_mul, mul_one] at hent
    rw [hM] at hent
    obtain ⟨k, hk⟩ := hdiv
    rw [hk] at hent
    push_cast at hent
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hk1 : (0 : ℝ) < k := by
      rw [← hent] at hpos; exact pos_of_mul_pos_right hpos hq'.le
    have hk1' : (1 : ℝ) ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast hk1
      exact_mod_cast this
    rw [one_div_one_div, ← hent]; nlinarith
  | invS r s hr hs hcop =>
    rw [ent_sigmaCusp_conj r s hr, hM 1 0, hM 1 1, hM 0 0, hM 0 1] at hent
    obtain ⟨k, hk⟩ := hdiv
    rw [hk] at hent
    push_cast at hent
    set z : ℤ := r * k + (M 1 1 - M 0 0) - s * M 0 1 with hz
    have hent' : γ = (r : ℝ) * s * z := by
      rw [← hent, hz]; push_cast; ring
    have hrs : (0 : ℝ) < (r : ℝ) * s := by positivity
    have hz0 : (0 : ℝ) < z := by
      rw [hent'] at hpos; exact pos_of_mul_pos_right hpos hrs.le
    have hz1 : (1 : ℝ) ≤ z := by
      have : (0 : ℤ) < z := by exact_mod_cast hz0
      exact_mod_cast this
    rw [one_div_one_div, hent']; nlinarith

/-- Entries of `σ_{1/s} g σ_{1/s}⁻¹` for `g` upper triangular. -/
lemma ent_sigmaCusp_conj' (r s : ℕ) (hr : 0 < r) (g : SL2R) (hg : ent g 1 0 = 0) :
    ent (sigmaCusp r s * g * (sigmaCusp r s)⁻¹) 0 0 = ent g 0 0 - s * r * ent g 0 1 ∧
    ent (sigmaCusp r s * g * (sigmaCusp r s)⁻¹) 0 1 = r * ent g 0 1 ∧
    ent (sigmaCusp r s * g * (sigmaCusp r s)⁻¹) 1 0 =
      s * (ent g 0 0 - ent g 1 1) - (s : ℝ) ^ 2 * r * ent g 0 1 ∧
    ent (sigmaCusp r s * g * (sigmaCusp r s)⁻¹) 1 1 = s * r * ent g 0 1 + ent g 1 1 := by
  obtain ⟨i00, i01, i10, i11⟩ := ent_inv (sigmaCusp r s)
  have hs : ∀ i j, ent (sigmaCusp r s) i j =
      (!![Real.sqrt r, 0; (s : ℝ) * Real.sqrt r, 1 / Real.sqrt r] : Matrix (Fin 2) (Fin 2) ℝ)
        i j := by
    intro i j; simp [sigmaCusp, hr, ent]
  have h0 : Real.sqrt (r : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hr)
  have h1 : Real.sqrt (r : ℝ) ^ 2 = r := Real.sq_sqrt (by positivity)
  simp only [ent_mul, i00, i01, i10, i11, hs, hg]
  simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp; linear_combination (-(s * ent g 0 1)) * h1
  · field_simp; linear_combination (ent g 0 1) * h1
  · field_simp; linear_combination (-(s ^ 2 * ent g 0 1)) * h1
  · field_simp; linear_combination (s * ent g 0 1) * h1

lemma int_of_real_eq {x : ℝ} {m : ℤ} (h : x = m) : ∃ k : ℤ, x = k := ⟨m, h⟩

/-- DI's `σ_{1/s}` is a scaling matrix of the cusp `1/s` of `Γ₀(rs)`, `(r,s) = 1`. -/
theorem isScalingMatrix_sigmaCusp_exc (r s : ℕ) (hr : 1 ≤ r) (hcop : Nat.Coprime r s) :
    IsScalingMatrix (r * s) (sigmaCusp r s) := by
  intro g
  have hr0 : 0 < r := hr
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  constructor
  · rintro ⟨h10, M, hM, hdiv⟩
    obtain ⟨e00, e01, e10, e11⟩ := ent_sigmaCusp_conj' r s hr0 g h10
    rw [hM] at e00 e01 e10 e11
    have hx : ent g 0 0 = ((M 0 0 + s * M 0 1 : ℤ) : ℝ) := by
      push_cast; rw [e00, e01]; ring
    have hz : ent g 1 1 = ((M 1 1 - s * M 0 1 : ℤ) : ℝ) := by
      push_cast; rw [e11, e01]; ring
    have hdet := ent_det g
    rw [h10, mul_zero, sub_zero, hx, hz] at hdet
    have hZ : (M 0 0 + s * M 0 1) * (M 1 1 - s * M 0 1) = 1 := by exact_mod_cast hdet
    have hxz : ent g 0 0 = ent g 1 1 := by
      rw [hx, hz]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hZ with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    -- `M 1 0 = -s * s * M 0 1`
    have hM10 : M 1 0 = -(s : ℤ) * s * M 0 1 := by
      have : ((M 1 0 : ℤ) : ℝ) = ((-(s : ℤ) * s * M 0 1 : ℤ) : ℝ) := by
        rw [e10, hxz]; push_cast; rw [e01]; ring
      exact_mod_cast this
    obtain ⟨k, hk⟩ := hdiv
    have hrd : (r : ℤ) ∣ s * M 0 1 := by
      by_cases hs : (s : ℤ) = 0
      · have hs' : s = 0 := by exact_mod_cast hs
        subst hs'
        have : r = 1 := by simpa using hcop
        subst this; simp
      · refine ⟨-k, ?_⟩
        have : (s : ℤ) * (s * M 0 1) = s * (r * -k) := by
          have := hk; rw [hM10] at this; push_cast at this; linear_combination -this
        exact mul_left_cancel₀ hs this
    have hr1 : (r : ℤ) ∣ M 0 1 :=
      (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hcop)).dvd_of_dvd_mul_left hrd
    obtain ⟨b, hb⟩ := hr1
    refine ⟨b, h10, ?_, ?_⟩
    · have : (r : ℝ) * ent g 0 1 = r * b := by
        rw [← e01, hb]; push_cast; ring
      exact mul_left_cancel₀ hrR.ne' this
    · rcases Int.eq_one_or_neg_one_of_mul_eq_one' hZ with ⟨a, b'⟩ | ⟨a, b'⟩
      · left; rw [hx, hz, a, b']; simp
      · right; rw [hx, hz, a, b']; simp
  · rintro ⟨b, h10, hb, hpm⟩
    refine ⟨h10, ?_⟩
    obtain ⟨e00, e01, e10, e11⟩ := ent_sigmaCusp_conj' r s hr0 g h10
    have hx : ∃ x : ℤ, ent g 0 0 = x ∧ ent g 1 1 = x := by
      rcases hpm with ⟨a, c⟩ | ⟨a, c⟩
      · exact ⟨1, by rw [a]; simp, by rw [c]; simp⟩
      · exact ⟨-1, by rw [a]; simp, by rw [c]; simp⟩
    obtain ⟨x, hx0, hx1⟩ := hx
    refine ⟨!![x - s * r * b, r * b; -(s : ℤ) ^ 2 * r * b, s * r * b + x], ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · simp [e00, hx0, hb]
      · simp [e01, hb]
      · simp [e10, hx0, hx1, hb]
      · simp [e11, hx1, hb]
    · simp; exact ⟨s * b, by ring⟩

/-- Basic facts on the cusps of `LichtmanCusp`: `q ≥ 1`, `μ = 1/q`, `σ` a scaling matrix. -/
theorem lichtmanCusp_facts {q : ℕ} {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ) :
    1 ≤ q ∧ μ = 1 / q ∧ IsScalingMatrix q σ := by
  cases hc with
  | infty q hq => exact ⟨hq, rfl, isScalingMatrix_one q⟩
  | invS r s hr hs h =>
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      by push_cast; rfl, isScalingMatrix_sigmaCusp_exc r s hr h⟩

end Goldbach1745928.V7.Spectral
