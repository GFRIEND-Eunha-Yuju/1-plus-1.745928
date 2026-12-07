import Mathlib

/-!
# Theorem 10.2, leaf: one-dimensional Fourier expansions (owner: yuju)

For `f` smooth and vanishing outside `(a, b)`:
* `ĉ_k = fourierCoeffOn f k` satisfies `|ĉ_k| ≤ ((b-a)/(2π|k|))^p sup |f^{(p)}|` (`k ≠ 0`);
* `f(x) = ∑_k ĉ_k e^{2πikx/(b-a)}` for `x ∈ [a, b]` (absolutely convergent).
Used for the separation of variables in the proof of Theorem 10.2 (product weights, in the
variables `log c` and `log |y|`).
-/

noncomputable section
open Complex Set MeasureTheory
namespace Goldbach1745928.V7.Spectral
namespace Fou

variable {a b : ℝ} {f : ℝ → ℂ}

lemma iteratedDeriv_zero_out (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hz : ∀ x, x ∉ Ioo a b → f x = 0) (j : ℕ) :
    ∀ x, x ∉ Ioo a b → iteratedDeriv j f x = 0 := by
  have hc : Continuous (iteratedDeriv j f) :=
    hf.continuous_iteratedDeriv j (by exact_mod_cast le_top)
  have h1 : ∀ x, x < a → iteratedDeriv j f x = 0 := fun x hx => by
    have hE : EqOn f (fun _ => (0 : ℂ)) (Iio a) := fun y hy => hz y (fun h => by
      simp only [mem_Ioo] at h; simp only [mem_Iio] at hy; linarith)
    rw [hE.iteratedDeriv_of_isOpen isOpen_Iio j hx, iteratedDeriv_const]
    split_ifs <;> rfl
  have h2 : ∀ x, b < x → iteratedDeriv j f x = 0 := fun x hx => by
    have hE : EqOn f (fun _ => (0 : ℂ)) (Ioi b) := fun y hy => hz y (fun h => by
      simp only [mem_Ioo] at h; simp only [mem_Ioi] at hy; linarith)
    rw [hE.iteratedDeriv_of_isOpen isOpen_Ioi j hx, iteratedDeriv_const]
    split_ifs <;> rfl
  have hcl : IsClosed {x | iteratedDeriv j f x = 0} := isClosed_eq hc continuous_const
  have hA : Iic a ⊆ {x | iteratedDeriv j f x = 0} := by
    rw [← closure_Iio]; exact hcl.closure_subset_iff.mpr fun y hy => h1 y hy
  have hB : Ici b ⊆ {x | iteratedDeriv j f x = 0} := by
    rw [← closure_Ioi]; exact hcl.closure_subset_iff.mpr fun y hy => h2 y hy
  intro x hx
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · exact hA hx
  · exact hB hx

lemma coeff_succ (hab : a < b) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hz : ∀ x, x ∉ Ioo a b → f x = 0) (j : ℕ) {k : ℤ} (hk : k ≠ 0) :
    fourierCoeffOn hab (iteratedDeriv j f) k =
      ((b - a) / (2 * Real.pi * I * k)) * fourierCoeffOn hab (iteratedDeriv (j + 1) f) k := by
  have hd : ∀ x, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := fun x => by
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)) x).hasDerivAt
  have hint : IntervalIntegrable (iteratedDeriv (j + 1) f) volume a b :=
    (hf.continuous_iteratedDeriv (j + 1) (by exact_mod_cast le_top)).intervalIntegrable _ _
  rw [fourierCoeffOn_of_hasDerivAt hab hk (fun x _ => hd x) hint]
  rw [iteratedDeriv_zero_out hf hz j a (by simp), iteratedDeriv_zero_out hf hz j b (by simp)]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

lemma coeff_iter (hab : a < b) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hz : ∀ x, x ∉ Ioo a b → f x = 0) (p : ℕ) {k : ℤ} (hk : k ≠ 0) :
    fourierCoeffOn hab f k =
      ((b - a) / (2 * Real.pi * I * k)) ^ p * fourierCoeffOn hab (iteratedDeriv p f) k := by
  induction p with
  | zero => simp
  | succ p ih => rw [ih, coeff_succ hab hf hz p hk, pow_succ]; ring

lemma norm_coeff_le (hab : a < b) {g : ℝ → ℂ} {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (k : ℤ) :
    ‖fourierCoeffOn hab g k‖ ≤ B := by
  rw [fourierCoeffOn_eq_integral, norm_smul]
  have h1 : ‖∫ x in a..b, fourier (-k) (x : AddCircle (b - a)) • g x‖ ≤ B * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => by
      rw [norm_smul, fourier_coe_apply, Complex.norm_exp]
      have : (2 * ↑Real.pi * I * ↑(-k) * ↑x / ↑(b - a) : ℂ).re = 0 := by
        rw [show (2 * ↑Real.pi * I * ↑(-k) * ↑x / ↑(b - a) : ℂ) =
          ((2 * Real.pi * (-k : ℝ) * x / (b - a) : ℝ) : ℂ) * I by push_cast; ring]
        rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
      rw [this, Real.exp_zero, one_mul]; exact hB x
  have hba : 0 < b - a := by linarith
  rw [abs_of_pos hba] at h1
  rw [norm_div, norm_one, Real.norm_of_nonneg hba.le]
  calc 1 / (b - a) * ‖∫ x in a..b, fourier (-k) (x : AddCircle (b - a)) • g x‖
      ≤ 1 / (b - a) * (B * (b - a)) := by gcongr
    _ = B := by field_simp

/-- Decay of the Fourier coefficients. -/
theorem norm_coeff_le_pow (hab : a < b) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hz : ∀ x, x ∉ Ioo a b → f x = 0) (p : ℕ) {B : ℝ}
    (hB : ∀ x, ‖iteratedDeriv p f x‖ ≤ B) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeffOn hab f k‖ ≤ ((b - a) / (2 * Real.pi * |(k : ℝ)|)) ^ p * B := by
  rw [coeff_iter hab hf hz p hk, norm_mul, norm_pow]
  have hba : 0 < b - a := by linarith
  have e : ‖(b - a : ℂ) / (2 * Real.pi * I * k)‖ = (b - a) / (2 * Real.pi * |(k : ℝ)|) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I]
    rw [show ((b : ℂ) - a) = ((b - a : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hba.le]
    simp [abs_of_pos Real.pi_pos]
  rw [e]
  gcongr
  exact norm_coeff_le hab hB k

/-- Absolute summability of the coefficients (from two derivatives). -/
theorem summable_coeff (hab : a < b) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hz : ∀ x, x ∉ Ioo a b → f x = 0) {B : ℝ} (hB : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ B) :
    Summable (fun k : ℤ => ‖fourierCoeffOn hab f k‖) := by
  have hg : Summable (fun k : ℤ => ((b - a) / (2 * Real.pi)) ^ 2 * B * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left _
  refine Summable.of_norm_bounded_eventually hg ?_
  have : {k : ℤ | k ≠ 0} ∈ Filter.cofinite := by
    rw [Filter.mem_cofinite]
    convert Set.finite_singleton (0 : ℤ); ext k; simp
  filter_upwards [this] with k hk
  rw [norm_norm]
  refine (norm_coeff_le_pow hab hf hz 2 hB hk).trans (le_of_eq ?_)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hpi := Real.pi_pos
  rw [div_pow, div_pow, mul_pow, sq_abs]
  field_simp

/-- **Fourier expansion** of a smooth function vanishing outside `(a, b)`, on `[a, b]`. -/
theorem hasSum_expansion (hab : a < b) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hz : ∀ x, x ∉ Ioo a b → f x = 0) {B : ℝ} (hB : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ B)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasSum (fun k : ℤ => fourierCoeffOn hab f k *
      Complex.exp (2 * Real.pi * I * k * x / (b - a))) (f x) := by
  have hsum := summable_coeff hab hf hz hB
  obtain ⟨T, rfl⟩ : ∃ T, b = a + T := ⟨b - a, by ring⟩
  have hT : 0 < T := by linarith
  have : Fact (0 < T) := ⟨hT⟩
  have hcont : Continuous (AddCircle.liftIoc T a f) := by
    refine AddCircle.liftIoc_continuous ?_ hf.continuous.continuousOn
    rw [hz a (by simp), hz (a + T) (by simp)]
  let F : C(AddCircle T, ℂ) := ⟨AddCircle.liftIoc T a f, hcont⟩
  have hcoef : ∀ k, fourierCoeff F k = fourierCoeffOn hab f k := fun k =>
    fourierCoeff_liftIoc_eq f k
  have hS : Summable (fourierCoeff F) := by
    refine Summable.of_norm ?_
    simp_rw [hcoef]; exact hsum
  have h := has_pointwise_sum_fourier_series_of_summable hS (x : AddCircle T)
  have hFx : F x = f x := by
    show AddCircle.liftIoc T a f x = f x
    rcases hx.1.lt_or_eq with h1 | h1
    · exact AddCircle.liftIoc_coe_apply ⟨h1, hx.2⟩
    · rw [← h1, ← AddCircle.coe_add_period T a, AddCircle.liftIoc_coe_apply ⟨by linarith, le_refl _⟩,
        hz a (by simp), hz (a + T) (by simp)]
  rw [hFx] at h
  simp_rw [hcoef, fourier_coe_apply, smul_eq_mul] at h
  rw [show ((a + T : ℝ) : ℂ) - a = T by push_cast; ring]
  exact h

end Fou
end Goldbach1745928.V7.Spectral
