import Goldbach1745928.V7.Spectral.Thm102Bump

/-!
# Spectral layer, Theorem 10.2: the twisted dyadic test functions (owner: yuju)

`fT τ y = y^{iτ} χ(y)` (`χ = chiP`, supported in `[1,4]`) and `psiT τ Z x = fT τ (x/Z)`.
`psiT τ Z` is a Kuznetsov test function (`KuzTest`) and lies in
`BesselBumpClass (Bχ (1+|τ|)²) Z` with `Bχ` absolute (`psiT_bump`).
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- `y^{iτ}` for `y > 0`. -/
def eT (τ : ℝ) (y : ℝ) : ℂ := Complex.exp (I * τ * (Real.log y : ℂ))

/-- `y ↦ y^{iτ} χ(y)`. -/
def fT (τ : ℝ) (y : ℝ) : ℂ := eT τ y * (chiP y : ℂ)

/-- `x ↦ (x/Z)^{iτ} χ(x/Z)`. -/
def psiT (τ Z : ℝ) (x : ℝ) : ℂ := fT τ (Z⁻¹ * x)

lemma norm_eT (τ y : ℝ) : ‖eT τ y‖ = 1 := by
  rw [eT, Complex.norm_exp]
  simp

lemma chiP_zero_near {y : ℝ} (hy : y < 1) : (fun z => chiP z) =ᶠ[nhds y] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds hy] with z hz using chiP_of_le (le_of_lt hz)

lemma fT_zero_near {τ y : ℝ} (hy : y < 1) : fT τ =ᶠ[nhds y] fun _ => 0 := by
  filter_upwards [chiP_zero_near hy] with z hz
  simp [fT, hz]

lemma hasDerivAt_eT (τ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (eT τ) (eT τ y * (I * τ * ((y⁻¹ : ℝ) : ℂ))) y := by
  have h1 : HasDerivAt (fun z : ℝ => (Real.log z : ℂ)) ((y⁻¹ : ℝ) : ℂ) y :=
    (Real.hasDerivAt_log hy.ne').ofReal_comp
  have h2 := (h1.const_mul (I * (τ : ℂ))).cexp
  have h3 : HasDerivAt (eT τ) (cexp (I * τ * (Real.log y : ℂ)) * (I * τ * ((y⁻¹ : ℝ) : ℂ))) y :=
    h2
  exact h3

lemma hasDerivAt_chiP (y : ℝ) :
    HasDerivAt (fun z : ℝ => (chiP z : ℂ)) ((deriv chiP y : ℝ) : ℂ) y :=
  ((chiP_contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt.ofReal_comp

/-- First derivative of `fT` on `y > 0`. -/
def D1 (τ y : ℝ) : ℂ :=
  eT τ y * (I * τ * ((y⁻¹ : ℝ) : ℂ) * (chiP y : ℂ) + ((deriv chiP y : ℝ) : ℂ))

/-- Second derivative of `fT` on `y > 0`. -/
def D2 (τ y : ℝ) : ℂ :=
  eT τ y * (I * τ * ((y⁻¹ : ℝ) : ℂ) *
      (I * τ * ((y⁻¹ : ℝ) : ℂ) * (chiP y : ℂ) + ((deriv chiP y : ℝ) : ℂ)) +
    (I * τ * ((-(y ^ 2)⁻¹ : ℝ) : ℂ) * (chiP y : ℂ) +
      I * τ * ((y⁻¹ : ℝ) : ℂ) * ((deriv chiP y : ℝ) : ℂ) +
      ((deriv (deriv chiP) y : ℝ) : ℂ)))

lemma hasDerivAt_fT (τ : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (fT τ) (D1 τ y) y := by
  have := (hasDerivAt_eT τ hy).mul (hasDerivAt_chiP y)
  exact this.congr_deriv (by simp only [D1]; ring)

lemma hasDerivAt_D1 (τ : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (D1 τ) (D2 τ y) y := by
  have hinv : HasDerivAt (fun z : ℝ => ((z⁻¹ : ℝ) : ℂ)) ((-(y ^ 2)⁻¹ : ℝ) : ℂ) y :=
    (hasDerivAt_inv hy.ne').ofReal_comp
  have hd1 : HasDerivAt (fun z : ℝ => ((deriv chiP z : ℝ) : ℂ))
      ((deriv (deriv chiP) y : ℝ) : ℂ) y := by
    have hc : ContDiff ℝ 2 chiP := chiP_contDiff
    have hdd : Differentiable ℝ (deriv chiP) :=
      (hc.iterate_deriv' 1 1).differentiable one_ne_zero
    exact (hdd y).hasDerivAt.ofReal_comp
  have h := (hasDerivAt_eT τ hy).mul
    ((((hinv.const_mul (I * (τ : ℂ))).mul (hasDerivAt_chiP y))).add hd1)
  exact h.congr_deriv (by simp only [D2, Pi.mul_apply, Pi.add_apply]; ring)


lemma fT_contDiff (τ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fT τ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge y 1 with hy | hy
  · exact contDiffAt_const.congr_of_eventuallyEq (fT_zero_near hy)
  · have hy0 : y ≠ 0 := by positivity
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ => (Real.log z : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (Real.contDiffAt_log.mpr hy0)
    have he : ContDiffAt ℝ (⊤ : ℕ∞) (eT τ) y :=
      Complex.contDiff_exp.contDiffAt.comp y (contDiffAt_const.mul hlog)
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ => (chiP z : ℂ)) y :=
      (Complex.ofRealCLM.contDiff.comp chiP_contDiff).contDiffAt
    exact he.mul hc

lemma iteratedDeriv_fT_zero {τ y : ℝ} (hy : y < 1) (k : ℕ) : iteratedDeriv k (fT τ) y = 0 := by
  rw [(fT_zero_near hy).iteratedDeriv_eq k]
  simp

lemma deriv_fT_eq {τ y : ℝ} (hy : 0 < y) : deriv (fT τ) y = D1 τ y :=
  (hasDerivAt_fT τ hy).deriv

lemma deriv2_fT_eq {τ y : ℝ} (hy : 0 < y) : deriv (deriv (fT τ)) y = D2 τ y := by
  have hev : deriv (fT τ) =ᶠ[nhds y] D1 τ := by
    filter_upwards [Ioi_mem_nhds hy] with z hz using deriv_fT_eq hz
  rw [hev.deriv_eq]
  exact (hasDerivAt_D1 τ hy).deriv

lemma norm_ofReal_le_of_abs {r B : ℝ} (h : |r| ≤ B) : ‖((r : ℝ) : ℂ)‖ ≤ B := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact h

lemma norm_Itau (τ r : ℝ) : ‖I * (τ : ℂ) * ((r : ℝ) : ℂ)‖ = |τ| * |r| := by
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, one_mul]

/-- Derivative bounds for `fT`, `k ≤ 2`, with an absolute constant. -/
theorem fT_deriv_bound : ∃ Bχ : ℝ, 0 ≤ Bχ ∧ ∀ τ : ℝ, ∀ k : ℕ, k ≤ 2 → ∀ y : ℝ,
    ‖iteratedDeriv k (fT τ) y‖ ≤ Bχ * (1 + |τ|) ^ 2 := by
  obtain ⟨B0, hB0, h0⟩ := chiP_deriv_bound 0
  obtain ⟨B1, hB1, h1⟩ := chiP_deriv_bound 1
  obtain ⟨B2, hB2, h2⟩ := chiP_deriv_bound 2
  simp only [iteratedDeriv_zero] at h0
  simp only [iteratedDeriv_one] at h1
  have h2' : ∀ y, |deriv (deriv chiP) y| ≤ B2 := by
    intro y; have := h2 y; rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  refine ⟨B0 + B1 + B2, by positivity, fun τ k hk y => ?_⟩
  have ht : 0 ≤ |τ| := abs_nonneg τ
  rcases lt_or_ge y 1 with hy | hy
  · rw [iteratedDeriv_fT_zero hy]; simp only [norm_zero]; positivity
  have hy0 : 0 < y := by linarith
  have hinv : |y⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hy0)]; exact inv_le_one_of_one_le₀ hy
  have hinv2 : |-(y ^ 2)⁻¹| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by nlinarith)
  have hA : ‖I * (τ : ℂ) * ((y⁻¹ : ℝ) : ℂ)‖ ≤ |τ| := by
    rw [norm_Itau]; nlinarith [abs_nonneg y⁻¹]
  have hA2 : ‖I * (τ : ℂ) * ((-(y ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ |τ| := by
    rw [norm_Itau]; nlinarith [abs_nonneg (-(y ^ 2)⁻¹)]
  have c0 : ‖((chiP y : ℝ) : ℂ)‖ ≤ B0 := norm_ofReal_le_of_abs (h0 y)
  have c1 : ‖((deriv chiP y : ℝ) : ℂ)‖ ≤ B1 := norm_ofReal_le_of_abs (h1 y)
  have c2 : ‖((deriv (deriv chiP) y : ℝ) : ℂ)‖ ≤ B2 := norm_ofReal_le_of_abs (h2' y)
  have hT : ‖I * (τ : ℂ) * ((y⁻¹ : ℝ) : ℂ) * (chiP y : ℂ) + ((deriv chiP y : ℝ) : ℂ)‖ ≤
      |τ| * B0 + B1 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ c1)
    rw [norm_mul]; exact mul_le_mul hA c0 (norm_nonneg _) ht
  have hsq : (B0 + B1 + B2) * (1 + |τ|) ^ 2 = (B0 + B1 + B2) + 2 * (|τ| * B0) +
      2 * (|τ| * B1) + 2 * (|τ| * B2) + |τ| * (|τ| * B0) + |τ| * (|τ| * B1) +
      |τ| * (|τ| * B2) := by ring
  have p0 := mul_nonneg ht hB0
  have p1 := mul_nonneg ht hB1
  have p2 := mul_nonneg ht hB2
  have q0 := mul_nonneg ht p0
  have q1 := mul_nonneg ht p1
  have q2 := mul_nonneg ht p2
  rw [hsq]
  interval_cases k
  · simp only [iteratedDeriv_zero, fT, norm_mul, norm_eT, one_mul]
    refine c0.trans ?_; linarith
  · rw [iteratedDeriv_one, deriv_fT_eq hy0, D1, norm_mul, norm_eT, one_mul]
    refine hT.trans ?_; linarith
  · rw [iteratedDeriv_succ, iteratedDeriv_one, deriv2_fT_eq hy0, D2, norm_mul, norm_eT, one_mul]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖I * (τ : ℂ) * ((y⁻¹ : ℝ) : ℂ) *
        (I * τ * ((y⁻¹ : ℝ) : ℂ) * (chiP y : ℂ) + ((deriv chiP y : ℝ) : ℂ))‖ ≤
        |τ| * (|τ| * B0 + B1) := by
      rw [norm_mul]; exact mul_le_mul hA hT (norm_nonneg _) ht
    have e2 : ‖I * (τ : ℂ) * ((-(y ^ 2)⁻¹ : ℝ) : ℂ) * (chiP y : ℂ) +
        I * τ * ((y⁻¹ : ℝ) : ℂ) * ((deriv chiP y : ℝ) : ℂ) +
        ((deriv (deriv chiP) y : ℝ) : ℂ)‖ ≤ |τ| * B0 + |τ| * B1 + B2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ?_ ?_)) c2)
      · rw [norm_mul]; exact mul_le_mul hA2 c0 (norm_nonneg _) ht
      · rw [norm_mul]; exact mul_le_mul hA c1 (norm_nonneg _) ht
    refine (add_le_add e1 e2).trans ?_
    rw [mul_add]; linarith


lemma support_psiT {τ Z : ℝ} (hZ : 0 < Z) : Function.support (psiT τ Z) ⊆ Set.Icc Z (4 * Z) := by
  intro x hx
  have hc : chiP (Z⁻¹ * x) ≠ 0 := by
    intro h; apply hx; simp [psiT, fT, h]
  obtain ⟨h1, h2⟩ := support_chiP hc
  have hZ' : Z⁻¹ * x * Z = x := by field_simp
  constructor <;> nlinarith

/-- **The twisted dyadic test functions are admissible**: `psiT τ Z` is a Kuznetsov test
function and lies in `BesselBumpClass (Bχ (1+|τ|)²) Z`, `Bχ` absolute. -/
theorem psiT_bump : ∃ Bχ : ℝ, 0 ≤ Bχ ∧ ∀ τ Z : ℝ, 0 < Z →
    BesselBumpClass (Bχ * (1 + |τ|) ^ 2) Z (psiT τ Z) ∧ KuzTest (psiT τ Z) := by
  obtain ⟨Bχ, hB, hbd⟩ := fT_deriv_bound
  refine ⟨Bχ, hB, fun τ Z hZ => ?_⟩
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (psiT τ Z) :=
    (fT_contDiff τ).comp (contDiff_const.mul contDiff_id)
  have hsupp := support_psiT (τ := τ) hZ
  refine ⟨⟨hcd, hsupp.trans (Set.Icc_subset_Icc le_rfl (by linarith)), ?_⟩, ?_⟩
  · intro k hk x
    have hk' : iteratedDeriv k (psiT τ Z) =
        fun x => Z⁻¹ ^ k • iteratedDeriv k (fT τ) (Z⁻¹ * x) :=
      iteratedDeriv_comp_const_smul ((fT_contDiff τ).of_le (by exact_mod_cast le_top)) Z⁻¹
    rw [hk', norm_smul, Real.rpow_neg hZ.le, Real.rpow_natCast, ← inv_pow, norm_pow,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd τ k hk _) (by positivity)
  · refine ⟨hcd.of_le (WithTop.coe_le_coe.mpr (le_top : ((3 : ℕ) : ℕ∞) ≤ ⊤)), ?_, ?_⟩
    · exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
    · refine (closure_minimal hsupp isClosed_Icc).trans ?_
      intro x hx; exact lt_of_lt_of_le hZ hx.1

end Thm102S

end Goldbach1745928.V7.Spectral
