import Goldbach1745928.V7.Spectral.ExceptionalTest

/-!
# Twisted test functions `c·y^{iβ} w(y)` (owner: spec2)

For Lemma 9.2 (DI Lemma 8.1): `kfun c β w y = c · exp(iβ log y) · w(y)` with `w` smooth,
supported in `[1,2]`.  It is smooth, supported in `[1,2]`, and
`‖kfun^{(j)}‖ ≤ ‖c‖ (1+|β|)² (C₀+C₁+C₂)` for `j ≤ 2`.
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

/-- `c · y^{iβ} · w(y)` (with `y^{iβ} := exp(iβ log y)`). -/
def kfun (c : ℂ) (β : ℝ) (w : ℝ → ℂ) (y : ℝ) : ℂ :=
  c * Complex.exp (I * β * (Real.log y : ℂ)) * w y

/-- The phase `p(y) = exp(iβ log y)`. -/
def phase (β : ℝ) (y : ℝ) : ℂ := Complex.exp (I * β * (Real.log y : ℂ))

lemma norm_phase (β y : ℝ) : ‖phase β y‖ = 1 := by
  unfold phase
  rw [show I * (β : ℂ) * (Real.log y : ℂ) = ((β * Real.log y : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma hasDerivAt_phase (β : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (phase β) (phase β y * (I * β / y)) y := by
  unfold phase
  have hl : HasDerivAt (fun y : ℝ => ((Real.log y : ℝ) : ℂ)) (((1 / y : ℝ)) : ℂ) y := by
    have := (Real.hasDerivAt_log hy).ofReal_comp
    simpa [one_div] using this
  have := (hl.const_mul (I * β)).cexp
  convert this using 1
  push_cast; ring

lemma contDiffAt_phase (β : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (phase β) y := by
  unfold phase
  have hl : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => ((Real.log y : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (Real.contDiffAt_log.mpr hy)
  exact Complex.contDiff_exp.contDiffAt.comp y (contDiffAt_const.mul hl)

lemma w_eventually_zero {w : ℝ → ℂ} (hsupp : Function.support w ⊆ Set.Icc 1 2) {y : ℝ}
    (hy : y < 1) : w =ᶠ[nhds y] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds hy] with z hz
  by_contra h
  exact absurd (hsupp h).1 (not_le.mpr hz)

lemma kfun_eq (c : ℂ) (β : ℝ) (w : ℝ → ℂ) : kfun c β w = fun y => c * phase β y * w y := rfl

lemma contDiff_kfun {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) (c : ℂ) (β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kfun c β w) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge y 1 with hy | hy
  · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [w_eventually_zero hsupp hy] with z hz
    simp [kfun, hz]
  · rw [kfun_eq]
    exact (contDiffAt_const.mul (contDiffAt_phase β (by linarith))).mul hw.contDiffAt

lemma support_kfun {w : ℝ → ℂ} (hsupp : Function.support w ⊆ Set.Icc 1 2) (c : ℂ) (β : ℝ) :
    Function.support (kfun c β w) ⊆ Set.Icc 1 2 := by
  intro y hy
  apply hsupp
  intro h
  apply hy
  simp [kfun, h]

/-- `r(y) = 1/y` as a complex number. -/
def rinv (y : ℝ) : ℂ := ((y⁻¹ : ℝ) : ℂ)

/-- First derivative of `kfun`. -/
def kD1 (c : ℂ) (β : ℝ) (w : ℝ → ℂ) (y : ℝ) : ℂ :=
  c * phase β y * (I * β * rinv y * w y + deriv w y)

/-- Second derivative of `kfun`. -/
def kD2 (c : ℂ) (β : ℝ) (w : ℝ → ℂ) (y : ℝ) : ℂ :=
  c * phase β y * (I * β * rinv y * (I * β * rinv y * w y + deriv w y) +
    (I * β * (-(rinv y) ^ 2) * w y + I * β * rinv y * deriv w y + deriv (deriv w) y))

lemma deriv_eventually_zero {w : ℝ → ℂ} (hsupp : Function.support w ⊆ Set.Icc 1 2) {y : ℝ}
    (hy : y < 1) : deriv w =ᶠ[nhds y] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds hy] with z hz
  rw [(w_eventually_zero hsupp hz).deriv_eq]; simp

lemma deriv2_zero {w : ℝ → ℂ} (hsupp : Function.support w ⊆ Set.Icc 1 2) {y : ℝ}
    (hy : y < 1) : deriv (deriv w) y = 0 := by
  rw [(deriv_eventually_zero hsupp hy).deriv_eq]; simp

lemma w_zero {w : ℝ → ℂ} (hsupp : Function.support w ⊆ Set.Icc 1 2) {y : ℝ} (hy : y < 1) :
    w y = 0 := (w_eventually_zero hsupp hy).eq_of_nhds

lemma deriv_zero' {w : ℝ → ℂ} (hsupp : Function.support w ⊆ Set.Icc 1 2) {y : ℝ} (hy : y < 1) :
    deriv w y = 0 := (deriv_eventually_zero hsupp hy).eq_of_nhds

lemma hasDerivAt_rinv {y : ℝ} (hy : y ≠ 0) : HasDerivAt rinv (-(rinv y) ^ 2) y := by
  unfold rinv
  have := (hasDerivAt_inv hy).ofReal_comp
  convert this using 1
  push_cast; ring

lemma hasDerivAt_kfun {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) (c : ℂ) (β : ℝ) (y : ℝ) :
    HasDerivAt (kfun c β w) (kD1 c β w y) y := by
  rcases lt_or_ge y 1 with hy | hy
  · have h0 : kD1 c β w y = 0 := by simp [kD1, w_zero hsupp hy, deriv_zero' hsupp hy]
    rw [h0]
    refine (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [w_eventually_zero hsupp hy] with z hz
    simp [kfun, hz]
  · have hy0 : y ≠ 0 := by linarith
    have hwd : HasDerivAt w (deriv w y) y :=
      (hw.differentiable (by simp)).differentiableAt.hasDerivAt
    have := ((hasDerivAt_phase β hy0).const_mul c).mul hwd
    refine (this.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => ?_)
    · simp only [kD1, rinv]; push_cast; ring
    · simp [kfun, phase]

lemma contDiff_deriv' {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv w) := by
  have := hw.iterate_deriv 1
  simpa using this

lemma hasDerivAt_kD1 {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) (c : ℂ) (β : ℝ) (y : ℝ) :
    HasDerivAt (kD1 c β w) (kD2 c β w y) y := by
  rcases lt_or_ge y 1 with hy | hy
  · have h0 : kD2 c β w y = 0 := by
      simp [kD2, w_zero hsupp hy, deriv_zero' hsupp hy, deriv2_zero hsupp hy]
    rw [h0]
    refine (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [w_eventually_zero hsupp hy, deriv_eventually_zero hsupp hy] with z hz hz'
    simp [kD1, hz, hz']
  · have hy0 : y ≠ 0 := by linarith
    have hwd : HasDerivAt w (deriv w y) y :=
      (hw.differentiable (by simp)).differentiableAt.hasDerivAt
    have hwd' : HasDerivAt (deriv w) (deriv (deriv w) y) y :=
      ((contDiff_deriv' hw).differentiable (by simp)).differentiableAt.hasDerivAt
    have hr := hasDerivAt_rinv hy0
    have hin := ((hr.const_mul (I * β)).mul hwd).add hwd'
    have := ((hasDerivAt_phase β hy0).const_mul c).mul hin
    refine (this.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => ?_)
    · simp only [kD2, Pi.mul_apply, Pi.add_apply, rinv]; push_cast; ring
    · simp only [kD1, Pi.mul_apply, Pi.add_apply]

lemma iteratedDeriv_kfun_one {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) (c : ℂ) (β : ℝ) :
    iteratedDeriv 1 (kfun c β w) = kD1 c β w := by
  rw [iteratedDeriv_one]; funext y; exact (hasDerivAt_kfun hw hsupp c β y).deriv

lemma iteratedDeriv_kfun_two {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) (c : ℂ) (β : ℝ) :
    iteratedDeriv 2 (kfun c β w) = kD2 c β w := by
  rw [iteratedDeriv_succ, iteratedDeriv_kfun_one hw hsupp]
  funext y; exact (hasDerivAt_kD1 hw hsupp c β y).deriv

lemma norm_rinv_le {y : ℝ} (hy : 1 ≤ y) : ‖rinv y‖ ≤ 1 := by
  unfold rinv
  rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
  exact inv_le_one_of_one_le₀ hy

/-- Derivative bounds for `kfun`. -/
lemma kfun_deriv_le {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {Cw : ℝ}
    (hC : ∀ j : ℕ, j ≤ 2 → ∀ y, ‖iteratedDeriv j w y‖ ≤ Cw) (c : ℂ) (β : ℝ) :
    ∀ j : ℕ, j ≤ 2 → ∀ y, ‖iteratedDeriv j (kfun c β w) y‖ ≤
      2 * ‖c‖ * (1 + |β|) ^ 2 * Cw := by
  have hC0 : ∀ y, ‖w y‖ ≤ Cw := fun y => by simpa using hC 0 (by norm_num) y
  have hC1 : ∀ y, ‖deriv w y‖ ≤ Cw := fun y => by
    simpa [iteratedDeriv_one] using hC 1 (by norm_num) y
  have hC2 : ∀ y, ‖deriv (deriv w) y‖ ≤ Cw := fun y => by
    have := hC 2 (by norm_num) y
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  have hCw : 0 ≤ Cw := (norm_nonneg _).trans (hC0 0)
  have hb : 0 ≤ |β| := abs_nonneg β
  have hβ : ‖(I * (β : ℂ))‖ = |β| := by simp
  have hcc : 0 ≤ ‖c‖ := norm_nonneg c
  intro j hj y
  rcases lt_or_ge y 1 with hy | hy
  · have hz : iteratedDeriv j (kfun c β w) y = 0 := by
      interval_cases j
      · simp [kfun, w_zero hsupp hy]
      · rw [iteratedDeriv_kfun_one hw hsupp]
        simp [kD1, w_zero hsupp hy, deriv_zero' hsupp hy]
      · rw [iteratedDeriv_kfun_two hw hsupp]
        simp [kD2, w_zero hsupp hy, deriv_zero' hsupp hy, deriv2_zero hsupp hy]
    rw [hz, norm_zero]; positivity
  · have hr := norm_rinv_le hy
    have hr0 : 0 ≤ ‖rinv y‖ := norm_nonneg _
    have hp := norm_phase β y
    interval_cases j
    · simp only [iteratedDeriv_zero, kfun_eq]
      rw [norm_mul, norm_mul, hp, mul_one]
      calc ‖c‖ * ‖w y‖ ≤ ‖c‖ * Cw := mul_le_mul_of_nonneg_left (hC0 y) hcc
        _ ≤ _ := by nlinarith [mul_nonneg hcc hCw, sq_nonneg |β|]
    · rw [iteratedDeriv_kfun_one hw hsupp]
      simp only [kD1]
      rw [norm_mul, norm_mul, hp, mul_one]
      have h1 : ‖I * β * rinv y * w y + deriv w y‖ ≤ |β| * Cw + Cw := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (hC1 y))
        rw [norm_mul, norm_mul, hβ]
        calc |β| * ‖rinv y‖ * ‖w y‖ ≤ |β| * 1 * Cw := by gcongr; exact hC0 y
          _ = _ := by ring
      calc ‖c‖ * ‖I * β * rinv y * w y + deriv w y‖ ≤ ‖c‖ * (|β| * Cw + Cw) :=
            mul_le_mul_of_nonneg_left h1 hcc
        _ ≤ _ := by nlinarith [mul_nonneg hcc hCw, mul_nonneg (mul_nonneg hcc hCw) hb,
            mul_nonneg (mul_nonneg hcc hCw) (sq_nonneg |β|)]
    · rw [iteratedDeriv_kfun_two hw hsupp]
      simp only [kD2]
      rw [norm_mul, norm_mul, hp, mul_one]
      have hrw : ‖I * β * rinv y * w y‖ ≤ |β| * Cw := by
        rw [norm_mul, norm_mul, hβ]
        calc |β| * ‖rinv y‖ * ‖w y‖ ≤ |β| * 1 * Cw := by gcongr; exact hC0 y
          _ = _ := by ring
      have h1 : ‖I * β * rinv y * w y + deriv w y‖ ≤ |β| * Cw + Cw :=
        (norm_add_le _ _).trans (add_le_add hrw (hC1 y))
      have h2 : ‖I * β * rinv y * (I * β * rinv y * w y + deriv w y)‖ ≤
          |β| * (|β| * Cw + Cw) := by
        rw [norm_mul, norm_mul, hβ]
        calc |β| * ‖rinv y‖ * ‖I * β * rinv y * w y + deriv w y‖ ≤ |β| * 1 * (|β| * Cw + Cw) := by
              gcongr
          _ = _ := by ring
      have h3 : ‖I * β * (-(rinv y) ^ 2) * w y‖ ≤ |β| * Cw := by
        rw [norm_mul, norm_mul, hβ, norm_neg, norm_pow]
        have : ‖rinv y‖ ^ 2 ≤ 1 := by nlinarith
        calc |β| * ‖rinv y‖ ^ 2 * ‖w y‖ ≤ |β| * 1 * Cw := by gcongr; exact hC0 y
          _ = _ := by ring
      have h4 : ‖I * β * rinv y * deriv w y‖ ≤ |β| * Cw := by
        rw [norm_mul, norm_mul, hβ]
        calc |β| * ‖rinv y‖ * ‖deriv w y‖ ≤ |β| * 1 * Cw := by gcongr; exact hC1 y
          _ = _ := by ring
      have h5 := (norm_add_le _ _).trans (add_le_add h2 ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h3 h4)) (hC2 y))))
      calc _ ≤ ‖c‖ * (|β| * (|β| * Cw + Cw) + (|β| * Cw + |β| * Cw + Cw)) :=
            mul_le_mul_of_nonneg_left h5 hcc
        _ ≤ _ := by nlinarith [mul_nonneg hcc hCw, mul_nonneg (mul_nonneg hcc hCw) hb,
            mul_nonneg (mul_nonneg hcc hCw) (sq_nonneg |β|)]

/-- Scaling a smooth `[1,2]`-supported function with explicit derivative bounds. -/
lemma bump_scale_explicit {k : ℝ → ℂ} (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hsupp : Function.support k ⊆ Set.Icc 1 2) {B : ℝ}
    (hB : ∀ j : ℕ, j ≤ 2 → ∀ y, ‖iteratedDeriv j k y‖ ≤ B) {X : ℝ} (hX : 0 < X) :
    BesselBumpClass B X (fun x => k (x / X)) := by
  refine ⟨hk.comp (contDiff_id.div_const X), ?_, ?_⟩
  · intro x hx
    obtain ⟨a, b⟩ := hsupp hx
    constructor
    · rwa [le_div_iff₀ hX, one_mul] at a
    · rw [div_le_iff₀ hX] at b; linarith
  · intro j hj x
    have hfun : (fun x => k (x / X)) = fun x => k (X⁻¹ * x) := by
      funext x; rw [div_eq_inv_mul]
    rw [hfun, iteratedDeriv_comp_const_smul (hk.of_le (by exact_mod_cast le_top)) X⁻¹]
    simp only
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hX, Real.rpow_neg hX.le,
      Real.rpow_natCast, inv_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB j hj _) (by positivity)

end Goldbach1745928.V7.Spectral
