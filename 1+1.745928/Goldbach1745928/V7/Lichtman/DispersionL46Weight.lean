import Goldbach1745928.V7.Lichtman.DispersionAbel
import Goldbach1745928.V7.Lichtman.DispersionL46Abel
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFourierIntegral

/-!
# Lemma 4.6, step 4: mixed differences of the weight `ψ̂₀(hκ/s) e(hκβ/s)`

`W(s,h) = ψ̂₀(hκ/s) e(hκβ/s) = ∫ ψ₀(t) e(hκ(β-t)/s) dt`, and for `G(s,h) = e(hγ/s)`
the mixed difference is `≤ 4π²hγ²/s³ + 2π|γ|/s²` (boundary differences `≤ 2π|γ|/s`,
`≤ 2πh|γ|/s²`). This gives the majorant `mW` of `abel2_bound` and its sum
`∑ mW ≤ 3(12π²T² + 14πT + 1)`, `T = h₁Γ/S`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MeasureTheory
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

/-- The weight left after Bezout: `W(s,h) = ψ̂₀(hκ/s) e(hκβ/s)`. -/
def wPhase (κ β : ℝ) (s h : ℕ) : ℂ :=
  psiHat ((h : ℝ) * κ / s) * eC ((h : ℝ) * κ * β / s)

theorem fourierChar_eq_eC (x : ℝ) : ((Real.fourierChar x : Circle) : ℂ) = eC x := by
  rw [Real.fourierChar_apply]; unfold eC; congr 1; push_cast; ring

theorem psiHat_eq_integral (y : ℝ) :
    psiHat y = ∫ t : ℝ, (dyadicCutoff t : ℂ) * eC (-(t * y)) := by
  unfold psiHat
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  simp only [Circle.smul_def, dyadicCutoffSchwartz_apply, smul_eq_mul, fourierChar_eq_eC]
  ring

theorem integrable_cutoff_mul_eC (c d : ℝ) :
    Integrable (fun t : ℝ => (dyadicCutoff t : ℂ) * eC (c * t + d)) := by
  have hi : Integrable (fun t : ℝ => (dyadicCutoff t : ℂ)) := by
    have := dyadicCutoffSchwartz.integrable (μ := volume)
    exact this.congr (Filter.Eventually.of_forall (fun t => dyadicCutoffSchwartz_apply t))
  refine hi.norm.mono' ?_ (Filter.Eventually.of_forall (fun t => ?_))
  · have hc : Continuous dyadicCutoff := dyadicCutoff_contDiff.continuous
    exact (by unfold eC; fun_prop :
      Continuous fun t : ℝ => (dyadicCutoff t : ℂ) * eC (c * t + d)).aestronglyMeasurable
  · rw [norm_mul, norm_eC, mul_one]

theorem wPhase_eq_integral (κ β : ℝ) (s h : ℕ) :
    wPhase κ β s h = ∫ t : ℝ, (dyadicCutoff t : ℂ) * eC ((h : ℝ) * (κ * (β - t)) / s) := by
  unfold wPhase
  rw [psiHat_eq_integral, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  simp only
  rw [mul_assoc, ← eC_add]
  congr 2
  ring

/-! ### Differences of `G(s,h) = e(hγ/s)` -/

theorem gdiff_h (γ : ℝ) {s : ℕ} (hs : 0 < s) (h : ℕ) :
    ‖eC ((h : ℝ) * γ / s) - eC (((h + 1 : ℕ) : ℝ) * γ / s)‖ ≤ 2 * π * |γ| / s := by
  refine (norm_eC_sub_le _ _).trans (le_of_eq ?_)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [show (h : ℝ) * γ / s - ((h + 1 : ℕ) : ℝ) * γ / s = -(γ / s) by push_cast; ring, abs_neg,
    abs_div, abs_of_pos hs']
  ring

theorem gdiff_s (γ : ℝ) {s : ℕ} (hs : 0 < s) (h : ℕ) :
    ‖eC ((h : ℝ) * γ / s) - eC ((h : ℝ) * γ / ((s + 1 : ℕ) : ℝ))‖ ≤
      2 * π * h * |γ| / (s : ℝ) ^ 2 := by
  refine (norm_eC_sub_le _ _).trans ?_
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have e : (h : ℝ) * γ / s - (h : ℝ) * γ / ((s + 1 : ℕ) : ℝ) = (h : ℝ) * γ / (s * (s + 1)) := by
    push_cast; field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h),
    abs_of_pos (by positivity : (0 : ℝ) < s * (s + 1))]
  have : (h : ℝ) * |γ| / (s * (s + 1)) ≤ h * |γ| / s ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  calc 2 * π * ((h : ℝ) * |γ| / (s * (s + 1))) ≤ 2 * π * (h * |γ| / s ^ 2) := by
        gcongr
    _ = _ := by ring

theorem gdiff_hs (γ : ℝ) {s : ℕ} (hs : 0 < s) (h : ℕ) :
    ‖eC ((h : ℝ) * γ / s) - eC (((h + 1 : ℕ) : ℝ) * γ / s) -
        (eC ((h : ℝ) * γ / ((s + 1 : ℕ) : ℝ)) - eC (((h + 1 : ℕ) : ℝ) * γ / ((s + 1 : ℕ) : ℝ)))‖ ≤
      4 * π ^ 2 * h * γ ^ 2 / (s : ℝ) ^ 3 + 2 * π * |γ| / (s : ℝ) ^ 2 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  set A := eC ((h : ℝ) * γ / s)
  set A' := eC ((h : ℝ) * γ / ((s + 1 : ℕ) : ℝ))
  set u := 1 - eC (γ / s)
  set u' := 1 - eC (γ / ((s + 1 : ℕ) : ℝ))
  have e1 : eC (((h + 1 : ℕ) : ℝ) * γ / s) = A * eC (γ / s) := by
    rw [← eC_add]; congr 1; push_cast; ring
  have e2 : eC (((h + 1 : ℕ) : ℝ) * γ / ((s + 1 : ℕ) : ℝ)) = A' * eC (γ / ((s + 1 : ℕ) : ℝ)) := by
    rw [← eC_add]; congr 1; push_cast; ring
  have key : A - eC (((h + 1 : ℕ) : ℝ) * γ / s) -
      (A' - eC (((h + 1 : ℕ) : ℝ) * γ / ((s + 1 : ℕ) : ℝ))) = (A - A') * u + A' * (u - u') := by
    rw [e1, e2]; simp only [u, u']; ring
  rw [key]
  have hu : ‖u‖ ≤ 2 * π * |γ| / s := by
    simp only [u]
    rw [norm_sub_rev, show (1 : ℂ) = eC 0 by simp [eC]]
    refine (norm_eC_sub_le _ _).trans (le_of_eq ?_)
    rw [sub_zero, abs_div, abs_of_pos hs']; ring
  have huu : ‖u - u'‖ ≤ 2 * π * |γ| / (s : ℝ) ^ 2 := by
    have := gdiff_s γ hs 1
    simp only [Nat.cast_one, one_mul, mul_one] at this
    simp only [u, u']
    rw [show (1 - eC (γ / s) - (1 - eC (γ / ((s + 1 : ℕ) : ℝ)))) =
      -(eC (γ / s) - eC (γ / ((s + 1 : ℕ) : ℝ))) by ring, norm_neg]
    linarith
  have hAA := gdiff_s γ hs h
  calc ‖(A - A') * u + A' * (u - u')‖ ≤ ‖A - A'‖ * ‖u‖ + ‖A'‖ * ‖u - u'‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ (2 * π * h * |γ| / (s : ℝ) ^ 2) * (2 * π * |γ| / s) + 1 * (2 * π * |γ| / (s : ℝ) ^ 2) := by
        gcongr
        · exact (norm_eC _).le
    _ = _ := by rw [show γ ^ 2 = |γ| ^ 2 from (sq_abs γ).symm]; field_simp; ring

/-! ### The majorant -/

/-- `G_γ(s,h) = e(hγ/s)`. -/
def gE (γ : ℝ) (s h : ℕ) : ℂ := eC ((h : ℝ) * γ / s)

/-- Majorant of the mixed difference. -/
def mG (Γ : ℝ) (s₁ h₁ s h : ℕ) : ℝ :=
  4 * π ^ 2 * h * Γ ^ 2 / (s : ℝ) ^ 3 + 2 * π * Γ / (s : ℝ) ^ 2 +
    (if s = s₁ then 2 * π * Γ / s else 0) + (if h = h₁ then 2 * π * h * Γ / (s : ℝ) ^ 2 else 0) +
    (if s = s₁ ∧ h = h₁ then 1 else 0)

theorem mG_nonneg {Γ : ℝ} (hΓ : 0 ≤ Γ) (s₁ h₁ s h : ℕ) : 0 ≤ mG Γ s₁ h₁ s h := by
  unfold mG
  have := Real.pi_pos
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    (try split_ifs) <;> positivity

theorem d2_gE_le {γ Γ : ℝ} (hγ : |γ| ≤ Γ) {s₁ h₁ s h : ℕ} (hs : 0 < s) (hss : s ≤ s₁)
    (hh : h ≤ h₁) : ‖d2 (gE γ) s₁ h₁ s h‖ ≤ mG Γ s₁ h₁ s h := by
  have hΓ : 0 ≤ Γ := (abs_nonneg _).trans hγ
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hp := Real.pi_pos
  have t1 : 0 ≤ 4 * π ^ 2 * h * Γ ^ 2 / (s : ℝ) ^ 3 := by positivity
  have t2 : 0 ≤ 2 * π * Γ / (s : ℝ) ^ 2 := by positivity
  have t3 : 0 ≤ 2 * π * Γ / (s : ℝ) := by positivity
  have t4 : 0 ≤ 2 * π * h * Γ / (s : ℝ) ^ 2 := by positivity
  have mono1 : 2 * π * |γ| / s ≤ 2 * π * Γ / s := by gcongr
  have mono2 : 2 * π * h * |γ| / (s : ℝ) ^ 2 ≤ 2 * π * h * Γ / (s : ℝ) ^ 2 := by gcongr
  have mono3 : 4 * π ^ 2 * h * γ ^ 2 / (s : ℝ) ^ 3 + 2 * π * |γ| / (s : ℝ) ^ 2 ≤
      4 * π ^ 2 * h * Γ ^ 2 / (s : ℝ) ^ 3 + 2 * π * Γ / (s : ℝ) ^ 2 := by
    have : γ ^ 2 ≤ Γ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hγ 2
    gcongr
  unfold d2 wbar mG
  rcases hss.lt_or_eq with hlt | heq <;> rcases hh.lt_or_eq with hlt' | heq'
  · have := gdiff_hs γ hs h
    try simp only [gE] at this
    rw [if_pos ⟨hss, hh⟩, if_pos ⟨by omega, hh⟩, if_pos ⟨hss, by omega⟩,
      if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have e : ∀ X Y Z U : ℂ, X - Y - Z + U = X - Z - (Y - U) := fun _ _ _ _ => by ring
    rw [e]
    simp only [gE]
    push_cast at this ⊢
    linarith
  · subst heq'
    have := gdiff_s γ hs h
    try simp only [gE] at this
    rw [if_pos ⟨hss, le_rfl⟩, if_pos ⟨by omega, le_rfl⟩, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl, if_neg (by omega)]
    simp only [gE]
    push_cast at this ⊢
    simp only [sub_zero, add_zero]
    linarith
  · subst heq
    have := gdiff_h γ hs h
    try simp only [gE] at this
    rw [if_pos ⟨le_rfl, hh⟩, if_neg (by omega), if_pos ⟨le_rfl, by omega⟩, if_neg (by omega),
      if_pos rfl, if_neg (by omega), if_neg (by omega)]
    simp only [gE]
    push_cast at this ⊢
    simp only [sub_zero, add_zero]
    linarith
  · subst heq heq'
    rw [if_pos ⟨le_rfl, le_rfl⟩, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos rfl, if_pos rfl, if_pos ⟨rfl, rfl⟩]
    simp only [gE, sub_zero, add_zero, norm_eC]
    linarith

theorem wbar_wPhase_eq (κ β : ℝ) (s₁ h₁ s h : ℕ) :
    wbar (wPhase κ β) s₁ h₁ s h =
      ∫ t : ℝ, (dyadicCutoff t : ℂ) * wbar (gE (κ * (β - t))) s₁ h₁ s h := by
  unfold wbar
  split_ifs
  · rw [wPhase_eq_integral]; rfl
  · simp

theorem integrable_wbar (κ β : ℝ) (s₁ h₁ s h : ℕ) :
    Integrable (fun t : ℝ => (dyadicCutoff t : ℂ) * wbar (gE (κ * (β - t))) s₁ h₁ s h) := by
  unfold wbar
  split_ifs
  · have := integrable_cutoff_mul_eC (-((h : ℝ) * κ / s)) ((h : ℝ) * κ * β / s)
    refine this.congr (Filter.Eventually.of_forall (fun t => ?_))
    simp only [gE]; congr 2; ring
  · simp

theorem d2_wPhase_eq (κ β : ℝ) (s₁ h₁ s h : ℕ) :
    d2 (wPhase κ β) s₁ h₁ s h =
      ∫ t : ℝ, (dyadicCutoff t : ℂ) * d2 (gE (κ * (β - t))) s₁ h₁ s h := by
  unfold d2
  rw [wbar_wPhase_eq, wbar_wPhase_eq, wbar_wPhase_eq, wbar_wPhase_eq]
  have i1 := integrable_wbar κ β s₁ h₁ s h
  have i2 := integrable_wbar κ β s₁ h₁ (s + 1) h
  have i3 := integrable_wbar κ β s₁ h₁ s (h + 1)
  have i4 := integrable_wbar κ β s₁ h₁ (s + 1) (h + 1)
  set F := fun (s' h' : ℕ) (t : ℝ) => (dyadicCutoff t : ℂ) * wbar (gE (κ * (β - t))) s₁ h₁ s' h'
  have j12 : Integrable (fun t => F s h t - F (s + 1) h t) := i1.sub i2
  have j123 : Integrable (fun t => F s h t - F (s + 1) h t - F s (h + 1) t) := j12.sub i3
  have e : ∀ t : ℝ, (dyadicCutoff t : ℂ) * (wbar (gE (κ * (β - t))) s₁ h₁ s h -
      wbar (gE (κ * (β - t))) s₁ h₁ (s + 1) h - wbar (gE (κ * (β - t))) s₁ h₁ s (h + 1) +
      wbar (gE (κ * (β - t))) s₁ h₁ (s + 1) (h + 1)) =
      F s h t - F (s + 1) h t - F s (h + 1) t + F (s + 1) (h + 1) t := by
    intro t; simp only [F]; ring
  simp_rw [e]
  rw [integral_add j123 i4, integral_sub j12 i3, integral_sub i1 i2]

theorem cutoff_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Set.Icc (1 / 2 : ℝ) 3) :
    dyadicCutoff t = 0 := by
  by_contra hn
  exact ht (dyadicCutoff_tsupport_subset (subset_closure hn))

/-- **Mixed-difference bound for the Lemma 4.6 weight.** -/
theorem d2_wPhase_le {κ β Γ : ℝ} (hΓ : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 3, |κ * (β - t)| ≤ Γ)
    {s₁ h₁ s h : ℕ} (hs : 0 < s) (hss : s ≤ s₁) (hh : h ≤ h₁) :
    ‖d2 (wPhase κ β) s₁ h₁ s h‖ ≤ 3 * mG Γ s₁ h₁ s h := by
  have hΓ0 : 0 ≤ Γ := (abs_nonneg _).trans (hΓ 1 ⟨by norm_num, by norm_num⟩)
  have hm0 := mG_nonneg hΓ0 s₁ h₁ s h
  rw [d2_wPhase_eq]
  have hi : Integrable (fun t : ℝ => dyadicCutoff t * mG Γ s₁ h₁ s h) := by
    have := dyadicCutoffSchwartz.integrable (μ := volume)
    have h2 : Integrable (fun t : ℝ => dyadicCutoff t) := by
      have := this.norm
      refine this.congr (Filter.Eventually.of_forall (fun t => ?_))
      simp [dyadicCutoffSchwartz_apply, abs_of_nonneg (dyadicCutoff_nonneg t)]
    exact h2.mul_const _
  refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall (fun t => ?_))).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dyadicCutoff_nonneg t)]
    by_cases ht : t ∈ Set.Icc (1 / 2 : ℝ) 3
    · exact mul_le_mul_of_nonneg_left (d2_gE_le (hΓ t ht) hs hss hh) (dyadicCutoff_nonneg t)
    · rw [cutoff_eq_zero_of_not_mem ht]; simp
  · rw [integral_mul_const, ← dyadicCutoffMass_eq_integral, mul_comm]
    exact mul_le_mul_of_nonneg_left dyadicCutoffMass_le_three hm0 |>.trans_eq (by ring)

theorem sum_ite_le_of_nonneg {α : Type*} [DecidableEq α] (A : Finset α) (a : α) {c : ℝ} (hc : 0 ≤ c) :
    ∑ x ∈ A, (if x = a then c else 0) ≤ c := by
  rw [Finset.sum_ite_eq']; split_ifs <;> linarith

/-- **Sum of the majorant**: `∑ mG ≤ 12π²T² + 14πT + 1` with `T = h₁Γ/S`. -/
theorem sum_mG_le {Γ S : ℝ} (hΓ : 0 ≤ Γ) (hS : 0 < S) {s₀ s₁ h₁ : ℕ}
    (hgt : ∀ s ∈ Ioc s₀ s₁, S < s) (hcard : ((Ioc s₀ s₁).card : ℝ) ≤ 3 * S) :
    ∑ s ∈ Ioc s₀ s₁, ∑ h ∈ Ioc 0 h₁, mG Γ s₁ h₁ s h ≤
      12 * π ^ 2 * (h₁ * Γ / S) ^ 2 + 14 * π * (h₁ * Γ / S) + 1 := by
  have hp := Real.pi_pos
  set A := 4 * π ^ 2 * h₁ * Γ ^ 2 / S ^ 3 + 2 * π * Γ / S ^ 2
  set B := 2 * π * Γ / S
  set C := 2 * π * h₁ * Γ / S ^ 2
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  have pt : ∀ s ∈ Ioc s₀ s₁, ∀ h ∈ Ioc 0 h₁, mG Γ s₁ h₁ s h ≤
      A + (if s = s₁ then B else 0) + (if h = h₁ then C else 0) +
        (if s = s₁ then (if h = h₁ then 1 else 0) else 0) := by
    intro s hs h hh
    have hSs : S < s := hgt s hs
    have hs0 : (0 : ℝ) < s := hS.trans hSs
    have hh1 : (h : ℝ) ≤ h₁ := by exact_mod_cast (Finset.mem_Ioc.mp hh).2
    have i3 : (1 : ℝ) / (s : ℝ) ^ 3 ≤ 1 / S ^ 3 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hS.le hSs.le 3)
    have i2 : (1 : ℝ) / (s : ℝ) ^ 2 ≤ 1 / S ^ 2 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hS.le hSs.le 2)
    have i1 : (1 : ℝ) / s ≤ 1 / S := one_div_le_one_div_of_le hS hSs.le
    unfold mG
    have a1 : 4 * π ^ 2 * h * Γ ^ 2 / (s : ℝ) ^ 3 ≤ 4 * π ^ 2 * h₁ * Γ ^ 2 / S ^ 3 := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div (4 * π ^ 2 * h₁ * Γ ^ 2)]
      gcongr
    have a2 : 2 * π * Γ / (s : ℝ) ^ 2 ≤ 2 * π * Γ / S ^ 2 := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div (2 * π * Γ)]; gcongr
    have a3 : 2 * π * Γ / (s : ℝ) ≤ B := by
      simp only [B]; rw [div_eq_mul_one_div, div_eq_mul_one_div (2 * π * Γ)]; gcongr
    have a4 : 2 * π * h * Γ / (s : ℝ) ^ 2 ≤ C := by
      simp only [C]; rw [div_eq_mul_one_div, div_eq_mul_one_div (2 * π * h₁ * Γ)]; gcongr
    have : (if s = s₁ ∧ h = h₁ then (1 : ℝ) else 0) =
        (if s = s₁ then (if h = h₁ then 1 else 0) else 0) := by
      by_cases h1 : s = s₁ <;> by_cases h2 : h = h₁ <;> simp [h1, h2]
    rw [this]
    have b3 : (if s = s₁ then 2 * π * Γ / (s : ℝ) else 0) ≤ if s = s₁ then B else 0 := by
      split_ifs <;> linarith
    have b4 : (if h = h₁ then 2 * π * h * Γ / (s : ℝ) ^ 2 else 0) ≤ if h = h₁ then C else 0 := by
      split_ifs <;> linarith
    simp only [A]
    linarith
  refine (Finset.sum_le_sum (fun s hs => Finset.sum_le_sum (pt s hs))).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  have e3 : ∑ x ∈ Ioc s₀ s₁, ((h₁ : ℝ) * if x = s₁ then B else 0) ≤ h₁ * B := by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_ite_le_of_nonneg _ _ hB)
      (Nat.cast_nonneg _)
  rw [Nat.card_Ioc] at hcard
  have e4 : ((s₁ - s₀ : ℕ) : ℝ) * ∑ i ∈ Ioc 0 h₁, (if i = h₁ then C else 0) ≤ 3 * S * C :=
    mul_le_mul hcard (sum_ite_le_of_nonneg _ _ hC) (Finset.sum_nonneg (fun _ _ => by
      split_ifs <;> linarith)) (by positivity)
  have e5 : ∑ x ∈ Ioc s₀ s₁, ∑ i ∈ Ioc 0 h₁,
      (if x = s₁ then (if i = h₁ then (1 : ℝ) else 0) else 0) ≤ 1 := by
    have : ∀ x ∈ Ioc s₀ s₁, ∑ i ∈ Ioc 0 h₁,
        (if x = s₁ then (if i = h₁ then (1 : ℝ) else 0) else 0) ≤ if x = s₁ then 1 else 0 := by
      intro x _
      split_ifs
      · exact sum_ite_le_of_nonneg _ _ zero_le_one
      · simp
    exact (Finset.sum_le_sum this).trans (sum_ite_le_of_nonneg _ _ zero_le_one)
  have e1 : ((s₁ - s₀ : ℕ) : ℝ) * ((h₁ : ℝ) * A) ≤ 3 * S * (h₁ * A) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have hfin : 3 * S * (h₁ * A) + h₁ * B + 3 * S * C + 1 =
      12 * π ^ 2 * (h₁ * Γ / S) ^ 2 + 14 * π * (h₁ * Γ / S) + 1 := by
    simp only [A, B, C]; field_simp; ring
  rw [← hfin]
  linarith

end

end Goldbach1745928.V7.Lichtman
