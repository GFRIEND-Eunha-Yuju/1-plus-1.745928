import Goldbach1745928.V7.Spectral.LargeSieveInfty

/-!
# Double coset representatives of `σ⁻¹ Γ₀(q) σ` are separated (owner: spec1)

For a scaling matrix `σ` of `Γ₀(q)` and representatives `p = (a, d)`, `p' = (a', d')` of
`B \ σ⁻¹Γ₀(q)σ / B` with lower-left entries `γ, γ' > 0`, the numbers
`γ d' - d γ' + k γ γ'` and `γ a' - a γ' + k γ γ'` (`k ∈ ℤ`) are lower-left entries of elements
of `σ⁻¹Γ₀(q)σ`, and they vanish only if `γ = γ'`, `p = p'` (scaling property).
This is the geometric input for the large sieve for the Kloosterman fractions `d/γ` at any
cusp (DI §?, Lichtman's cusps `∞` and `1/s`).
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral

lemma lsEnt_mul (g h : SL2R) (i j : Fin 2) :
    ent (g * h) i j = ent g i 0 * ent h 0 j + ent g i 1 * ent h 1 j := by
  simp [ent, Matrix.mul_apply, Fin.sum_univ_two]

lemma lsEnt_inv (g : SL2R) :
    ent g⁻¹ 0 0 = ent g 1 1 ∧ ent g⁻¹ 0 1 = -ent g 0 1 ∧
    ent g⁻¹ 1 0 = -ent g 1 0 ∧ ent g⁻¹ 1 1 = ent g 0 0 := by
  simp [ent, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma inGamma0_mul {q : ℕ} {g h : SL2R} (hg : InGamma0 q g) (hh : InGamma0 q h) :
    InGamma0 q (g * h) := by
  obtain ⟨M, hM, hq⟩ := hg
  obtain ⟨M', hM', hq'⟩ := hh
  refine ⟨M * M', fun i j => ?_, ?_⟩
  · rw [lsEnt_mul, hM, hM, hM', hM']
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left hq _) (dvd_mul_of_dvd_right hq' _)

lemma inGamma0_inv {q : ℕ} {g : SL2R} (hg : InGamma0 q g) : InGamma0 q g⁻¹ := by
  obtain ⟨M, hM, hq⟩ := hg
  obtain ⟨e00, e01, e10, e11⟩ := lsEnt_inv g
  refine ⟨!![M 1 1, -M 0 1; -M 1 0, M 0 0], fun i j => ?_, by simpa using hq⟩
  fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11, hM]

/-- The translation `(1 k; 0 1)`. -/
def tr (k : ℤ) : SL2R := intSL 1 k 0 1 (by ring)

lemma ent_tr (k : ℤ) :
    ent (tr k) 0 0 = 1 ∧ ent (tr k) 0 1 = k ∧ ent (tr k) 1 0 = 0 ∧ ent (tr k) 1 1 = 1 := by
  simp [tr, ent, intSL]

lemma inGamma0_conj_tr {q : ℕ} {σ : SL2R} (hσ : IsScalingMatrix q σ) (k : ℤ) :
    InGamma0 q (σ * tr k * σ⁻¹) :=
  ((hσ (tr k)).mpr ⟨k, (ent_tr k).2.2.1, (ent_tr k).2.1, Or.inl ⟨(ent_tr k).1,
    (ent_tr k).2.2.2⟩⟩).2

/-- Unpacking a representative. -/
lemma exists_of_mem_reps {q : ℕ} {σ : SL2R} {γ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ doubleCosetReps q σ σ γ) :
    0 < γ ∧ 0 ≤ p.1 ∧ p.1 < γ ∧ 0 ≤ p.2 ∧ p.2 < γ ∧ ∃ h : SL2R, InGamma0 q h ∧
      ent (σ⁻¹ * h * σ) 1 0 = γ ∧ ent (σ⁻¹ * h * σ) 0 0 = p.1 ∧
      ent (σ⁻¹ * h * σ) 1 1 = p.2 := by
  obtain ⟨h0, h1, h2, h3, h⟩ := hp
  exact ⟨lt_of_le_of_lt h0 h1, h0, h1, h2, h3, h⟩

/-- An integer `k` with `|k t| < t` is zero. -/
lemma int_eq_zero_of_abs_mul_lt {k : ℤ} {t x : ℝ} (ht : 0 < t) (hx : (k : ℝ) * t = x)
    (h1 : -t < x) (h2 : x < t) : k = 0 := by
  have a1 : (k : ℝ) < 1 := by
    by_contra hc; push Not at hc; nlinarith
  have a2 : (-1 : ℝ) < k := by
    by_contra hc; push Not at hc; nlinarith
  have b1 : k < 1 := by exact_mod_cast a1
  have b2 : -1 < k := by exact_mod_cast a2
  omega

lemma conj_conj (σ X : SL2R) : σ * (σ⁻¹ * X * σ) * σ⁻¹ = X := by group

/-- Elements of `σ⁻¹Γ₀(q)σ` with lower-left entry `0` are `±(1 t; 0 1)`. -/
lemma fix_infty {q : ℕ} {σ : SL2R} (hσ : IsScalingMatrix q σ) {X : SL2R}
    (hX : InGamma0 q X) (h10 : ent (σ⁻¹ * X * σ) 1 0 = 0) :
    ∃ t : ℤ, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ent (σ⁻¹ * X * σ) 0 0 = ε ∧
      ent (σ⁻¹ * X * σ) 0 1 = t ∧ ent (σ⁻¹ * X * σ) 1 1 = ε := by
  obtain ⟨t, -, h01, hpm⟩ := (hσ (σ⁻¹ * X * σ)).mp ⟨h10, by rwa [conj_conj]⟩
  rcases hpm with ⟨a, d⟩ | ⟨a, d⟩
  · exact ⟨t, 1, Or.inl rfl, a, h01, d⟩
  · exact ⟨t, -1, Or.inr rfl, a, h01, d⟩

/-- **Separation of the lower-right entries.**  For representatives `p, p'` with moduli
`γ, γ'` and `k ∈ ℤ`, `γ d' - d γ' + k γ γ'` is the lower-left entry of an element of
`σ⁻¹Γ₀(q)σ`, and it vanishes only for `γ = γ'`, `p = p'`, `k = 0`. -/
theorem reps_sep_right {q : ℕ} {σ : SL2R} (hσ : IsScalingMatrix q σ) {γ γ' : ℝ}
    {p p' : ℝ × ℝ} (hp : p ∈ doubleCosetReps q σ σ γ) (hp' : p' ∈ doubleCosetReps q σ σ γ')
    (k : ℤ) :
    (∃ X : SL2R, InGamma0 q X ∧ ent (σ⁻¹ * X * σ) 1 0 = γ * p'.2 - p.2 * γ' + k * γ * γ') ∧
    (γ * p'.2 - p.2 * γ' + k * γ * γ' = 0 → γ = γ' ∧ p = p' ∧ k = 0) := by
  obtain ⟨hγ, ha0, haγ, hd0, hdγ, h, hh, e10, e00, e11⟩ := exists_of_mem_reps hp
  obtain ⟨hγ', ha0', haγ', hd0', hdγ', h', hh', e10', e00', e11'⟩ := exists_of_mem_reps hp'
  set X := h * (h' * (σ * tr k * σ⁻¹))⁻¹ with hXdef
  have hX : InGamma0 q X :=
    inGamma0_mul hh (inGamma0_inv (inGamma0_mul hh' (inGamma0_conj_tr hσ k)))
  set g := σ⁻¹ * h * σ
  set g' := σ⁻¹ * h' * σ
  have hE : σ⁻¹ * X * σ = g * (g' * tr k)⁻¹ := by simp only [hXdef, g, g']; group
  have hFix := fun (h0 : ent (σ⁻¹ * X * σ) 1 0 = 0) => fix_infty hσ hX h0
  set E := σ⁻¹ * X * σ with hEdef
  have hg : g = E * (g' * tr k) := by rw [hE]; group
  clear_value g g' E
  obtain ⟨t00, t01, t10, t11⟩ := ent_tr k
  obtain ⟨i00, i01, i10, i11⟩ := lsEnt_inv (g' * tr k)
  have hLL : ent E 1 0 = γ * p'.2 - p.2 * γ' + k * γ * γ' := by
    rw [hE, lsEnt_mul, i00, i10, lsEnt_mul, lsEnt_mul, t01, t11, t00, t10]
    rw [e10, e11, e10', e11']; ring
  refine ⟨⟨X, hX, by rw [← hEdef]; exact hLL⟩, fun h0 => ?_⟩
  have f10 : ent E 1 0 = 0 := hLL.trans h0
  obtain ⟨t, ε, hε, f00, f01, f11⟩ := hFix f10
  have gLL : ent g 1 0 = ε * γ' := by
    rw [hg, lsEnt_mul, lsEnt_mul, lsEnt_mul, f10, f11, t00, t10, e10']; ring
  have gLR : ent g 1 1 = ε * (k * γ' + p'.2) := by
    rw [hg, lsEnt_mul, lsEnt_mul, lsEnt_mul, f10, f11, t01, t11, e10', e11']; ring
  have gUL : ent g 0 0 = ε * p'.1 + t * γ' := by
    rw [hg, lsEnt_mul, lsEnt_mul, lsEnt_mul, f00, f01, t00, t10, e00', e10']; ring
  rw [e10] at gLL; rw [e11] at gLR; rw [e00] at gUL
  have hε1 : ε = 1 := by
    rcases hε with h1 | h1
    · exact h1
    · rw [h1] at gLL; linarith
  subst hε1
  have hγeq : γ = γ' := by linarith
  have hk : k = 0 := int_eq_zero_of_abs_mul_lt hγ' (x := p.2 - p'.2) (by linarith)
    (by linarith) (by linarith)
  have ht : t = 0 := int_eq_zero_of_abs_mul_lt hγ' (x := p.1 - p'.1) (by linarith)
    (by linarith) (by linarith)
  subst hk; subst ht
  refine ⟨hγeq, Prod.ext (by simpa using gUL) (by simpa using gLR), rfl⟩

/-- **Separation of the upper-left entries** (the mirror image of `reps_sep_right`). -/
theorem reps_sep_left {q : ℕ} {σ : SL2R} (hσ : IsScalingMatrix q σ) {γ γ' : ℝ}
    {p p' : ℝ × ℝ} (hp : p ∈ doubleCosetReps q σ σ γ) (hp' : p' ∈ doubleCosetReps q σ σ γ')
    (k : ℤ) :
    (∃ X : SL2R, InGamma0 q X ∧ ent (σ⁻¹ * X * σ) 1 0 = γ * p'.1 - p.1 * γ' + k * γ * γ') ∧
    (γ * p'.1 - p.1 * γ' + k * γ * γ' = 0 → γ = γ' ∧ p = p' ∧ k = 0) := by
  obtain ⟨hγ, ha0, haγ, hd0, hdγ, h, hh, e10, e00, e11⟩ := exists_of_mem_reps hp
  obtain ⟨hγ', ha0', haγ', hd0', hdγ', h', hh', e10', e00', e11'⟩ := exists_of_mem_reps hp'
  set X := (σ * tr k * σ⁻¹ * h')⁻¹ * h with hXdef
  have hX : InGamma0 q X :=
    inGamma0_mul (inGamma0_inv (inGamma0_mul (inGamma0_conj_tr hσ k) hh')) hh
  set g := σ⁻¹ * h * σ
  set g' := σ⁻¹ * h' * σ
  have hE : σ⁻¹ * X * σ = (tr k * g')⁻¹ * g := by simp only [hXdef, g, g']; group
  have hFix := fun (h0 : ent (σ⁻¹ * X * σ) 1 0 = 0) => fix_infty hσ hX h0
  set E := σ⁻¹ * X * σ with hEdef
  have hg : g = (tr k * g') * E := by rw [hE]; group
  clear_value g g' E
  obtain ⟨t00, t01, t10, t11⟩ := ent_tr k
  obtain ⟨i00, i01, i10, i11⟩ := lsEnt_inv (tr k * g')
  have hLL : ent E 1 0 = γ * p'.1 - p.1 * γ' + k * γ * γ' := by
    rw [hE, lsEnt_mul, i10, i11, lsEnt_mul, lsEnt_mul, t00, t01, t10, t11]
    rw [e10, e00, e10', e00']; ring
  refine ⟨⟨X, hX, by rw [← hEdef]; exact hLL⟩, fun h0 => ?_⟩
  have f10 : ent E 1 0 = 0 := hLL.trans h0
  obtain ⟨t, ε, hε, f00, f01, f11⟩ := hFix f10
  have gLL : ent g 1 0 = ε * γ' := by
    rw [hg, lsEnt_mul, lsEnt_mul, lsEnt_mul, f10, f00, t10, t11, e10']; ring
  have gUL : ent g 0 0 = ε * (p'.1 + k * γ') := by
    rw [hg, lsEnt_mul, lsEnt_mul, lsEnt_mul, f10, f00, t00, t01, e10', e00']; ring
  have gLR : ent g 1 1 = ε * p'.2 + t * γ' := by
    rw [hg, lsEnt_mul, lsEnt_mul, lsEnt_mul, f01, f11, t10, t11, e10', e11']; ring
  rw [e10] at gLL; rw [e11] at gLR; rw [e00] at gUL
  have hε1 : ε = 1 := by
    rcases hε with h1 | h1
    · exact h1
    · rw [h1] at gLL; linarith
  subst hε1
  have hγeq : γ = γ' := by linarith
  have hk : k = 0 := int_eq_zero_of_abs_mul_lt hγ' (x := p.1 - p'.1) (by linarith)
    (by linarith) (by linarith)
  have ht : t = 0 := int_eq_zero_of_abs_mul_lt hγ' (x := p.2 - p'.2) (by linarith)
    (by linarith) (by linarith)
  subst hk; subst ht
  refine ⟨hγeq, Prod.ext (by simpa using gUL) (by simpa using gLR), rfl⟩

end Goldbach1745928.V7.Spectral
