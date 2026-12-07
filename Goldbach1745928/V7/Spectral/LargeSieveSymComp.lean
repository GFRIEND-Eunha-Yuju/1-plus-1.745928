import Goldbach1745928.V7.Spectral.LargeSieveSymInv

/-!
# Symbol classes: refined composition (spec1, leaf L3c)

`comp_hi`: Faà di Bruno bound using only derivatives of order `≥ 1` of both functions
(subtract the constant `g (f x)`).  `exp_hi`: if `‖α^{(i)}‖ ≤ T D^i` (`1 ≤ i ≤ J`, `T ≤ 1`,
`α` real-valued) then `‖(e(α))^{(n)}‖ ≤ n! · T (2π)^J · D^n` — the derivatives of `e(α)` keep the
small factor `T`, which the plain `SymOn.comp` loses.
-/

namespace Goldbach1745928.V7.Spectral.NSP

open Nat

theorem comp_hi {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {J : ℕ} {U : Set ℝ} (hU : IsOpen U) {D C : ℝ}
    {f : ℝ → F} (hf : ContDiffOn ℝ J f U) {t : Set F} (ht : UniqueDiffOn ℝ t)
    (hft : Set.MapsTo f U t) {g : F → G} (hg : ContDiffOn ℝ J g t) {x : ℝ} (hx : x ∈ U)
    (hfD : ∀ i, 1 ≤ i → i ≤ J → ‖iteratedDerivWithin i f U x‖ ≤ D ^ i)
    (hC : ∀ i, 1 ≤ i → i ≤ J → ‖iteratedFDerivWithin ℝ i g t (f x)‖ ≤ C)
    {n : ℕ} (hn1 : 1 ≤ n) (hnJ : n ≤ J) :
    ‖iteratedDerivWithin n (fun y => g (f y)) U x‖ ≤ n ! * C * D ^ n := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 le_rfl (hn1.trans hnJ))
  set c := g (f x)
  set g' : F → G := fun y => -c + g y
  have hg' : ContDiffOn ℝ J g' t := contDiffOn_const.add hg
  have hgi : ∀ i, 1 ≤ i → i ≤ J → ∀ y ∈ t,
      iteratedFDerivWithin ℝ i g' t y = iteratedFDerivWithin ℝ i g t y := by
    intro i hi hiJ y hy
    have := iteratedFDerivWithin_add_apply (i := i) (f := fun _ : F => -c) (g := g)
      (contDiffWithinAt_const) ((hg y hy).of_le (by exact_mod_cast hiJ)) ht hy
    rw [show g' = (fun _ : F => -c) + g from rfl, this,
      iteratedFDerivWithin_const_of_ne (by omega)]; simp
  have key := norm_iteratedFDerivWithin_comp_le (n := n) (x := x) hg' hf (by exact_mod_cast hnJ) ht
    hU.uniqueDiffOn hft hx (C := C) (D := D) (fun i hi => by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; simp [g', c, hC0]
      · rw [hgi i hpos (hi.trans hnJ) (f x) (hft hx)]; exact hC i hpos (hi.trans hnJ))
    (fun i hi1 hi => by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      exact hfD i hi1 (hi.trans hnJ))
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at key
  have : iteratedDerivWithin n (g' ∘ f) U x = iteratedDerivWithin n (fun y => g (f y)) U x :=
    iteratedDerivWithin_const_add (f := fun y => g (f y)) (by omega) (-c)
  rw [← this]; exact key

lemma iter_deriv_cexp_real (c : ℂ) (n : ℕ) :
    deriv^[n] (fun w : ℝ => Complex.exp (c * w)) = fun w : ℝ => c ^ n * Complex.exp (c * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext w
    have h1 : HasDerivAt (fun z : ℂ => c ^ n * Complex.exp (c * z))
        (c ^ n * (Complex.exp (c * w) * c)) (w : ℂ) := by
      refine HasDerivAt.const_mul _ ?_
      have := (Complex.hasDerivAt_exp (c * w)).comp (w : ℂ) ((hasDerivAt_id (w : ℂ)).const_mul c)
      simpa [Function.comp_def] using this
    rw [h1.comp_ofReal.deriv]; ring

lemma norm_iteratedFDeriv_cexp_real (c : ℂ) (n : ℕ) (w : ℝ) :
    ‖iteratedFDeriv ℝ n (fun w : ℝ => Complex.exp (c * w)) w‖ =
      ‖c‖ ^ n * ‖Complex.exp (c * w)‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
    iter_deriv_cexp_real, norm_mul, norm_pow]

theorem exp_hi {J : ℕ} {U : Set ℝ} (hU : IsOpen U) {T D : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    {α : ℝ → ℝ} (hα : ContDiffOn ℝ J α U) {x : ℝ} (hx : x ∈ U)
    (hαD : ∀ i, 1 ≤ i → i ≤ J → ‖iteratedDerivWithin i α U x‖ ≤ T * D ^ i)
    {n : ℕ} (hn1 : 1 ≤ n) (hnJ : n ≤ J) :
    ‖iteratedDerivWithin n (fun y => Complex.exp (2 * Real.pi * Complex.I * α y)) U x‖ ≤
      n ! * (T * (2 * Real.pi) ^ J) * D ^ n := by
  set c : ℂ := 2 * Real.pi * Complex.I * T
  have hfg : (fun y => Complex.exp (2 * Real.pi * Complex.I * α y)) =
      fun y => (fun w : ℝ => Complex.exp (c * w)) ((fun y => T⁻¹ * α y) y) := by
    funext y; congr 1; simp only [c]; push_cast
    have : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
    field_simp
  rw [hfg]
  have hf : ContDiffOn ℝ J (fun y => T⁻¹ * α y) U := contDiffOn_const.mul hα
  refine comp_hi hU hf uniqueDiffOn_univ (Set.mapsTo_univ _ _)
    (g := fun w : ℝ => Complex.exp (c * w))
    ((Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffOn)
    hx (fun i hi1 hiJ => ?_) (fun i hi1 hiJ => ?_) hn1 hnJ
  · rw [iteratedDerivWithin_const_mul_field]
    rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hT0]
    calc T⁻¹ * ‖iteratedDerivWithin i α U x‖ ≤ T⁻¹ * (T * D ^ i) :=
          mul_le_mul_of_nonneg_left (hαD i hi1 hiJ) (by positivity)
      _ = D ^ i := by field_simp
  · rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_cexp_real]
    have hc : ‖c‖ = 2 * Real.pi * T := by
      simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hT0]; ring
    have he : ‖Complex.exp (c * ((T⁻¹ * α x : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [c]
    rw [he, mul_one, hc, mul_pow]
    have h2 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc (2 * Real.pi) ^ i * T ^ i ≤ (2 * Real.pi) ^ J * T ^ 1 :=
          mul_le_mul (pow_le_pow_right₀ h2 hiJ) (pow_le_pow_of_le_one hT0.le hT1 hi1)
            (by positivity) (by positivity)
      _ = T * (2 * Real.pi) ^ J := by ring

/-- Refined reciprocal: `‖r‖ ≥ m` and `‖r^{(i)}‖ ≤ M D^i` for `1 ≤ i ≤ J` give
`1/r ∈ SymOn J U (J!·J! 2^{J+1}/m) (max 1 (M/m) · D)`. -/
theorem SymOn.inv_hi {J : ℕ} {U : Set ℝ} (hU : IsOpen U) {M D m : ℝ} (hD : 0 ≤ D)
    (hm : 0 < m) {r : ℝ → ℂ} (hr : ContDiffOn ℝ J r U) (hrm : ∀ x ∈ U, m ≤ ‖r x‖)
    (hrD : ∀ x ∈ U, ∀ i, 1 ≤ i → i ≤ J → ‖iteratedDerivWithin i r U x‖ ≤ M * D ^ i) :
    SymOn J U (J ! * (J ! * 2 ^ (J + 1)) / m) (max 1 (M / m) * D) (fun x => (r x)⁻¹) := by
  set t : Set ℂ := {z | 1 / 2 < ‖z‖}
  have ht : IsOpen t := isOpen_lt continuous_const continuous_norm
  have ht0 : ∀ z ∈ t, z ≠ 0 := fun z hz h => by
    simp only [t, Set.mem_ofPred_eq, h, norm_zero] at hz; linarith
  set f : ℝ → ℂ := fun x => (m : ℂ)⁻¹ * r x
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hf : ContDiffOn ℝ J f U := contDiffOn_const.mul hr
  have hft : Set.MapsTo f U t := fun x hx => by
    show 1 / 2 < ‖(m : ℂ)⁻¹ * r x‖
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
    rw [inv_mul_eq_div, lt_div_iff₀ hm]; linarith [hrm x hx]
  have hg : ContDiffOn ℝ J (fun z : ℂ => z⁻¹) t :=
    fun z hz => (contDiffAt_inv ℝ (ht0 z hz)).contDiffWithinAt
  have hrinv : (fun x => (r x)⁻¹) = fun x => (m : ℂ)⁻¹ * (fun z : ℂ => z⁻¹) (f x) := by
    funext x; simp only [f]; field_simp
  have hJ0 : (0 : ℝ) < J ! * 2 ^ (J + 1) := by positivity
  have hM1 : 1 ≤ max 1 (M / m) := le_max_left _ _
  refine ⟨?_, fun x hx j hj => ?_⟩
  · rw [hrinv]; exact contDiffOn_const.mul (hg.comp hf hft)
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    simp only [iteratedDerivWithin_zero, pow_zero, mul_one, norm_inv]
    have h1 : (‖r x‖)⁻¹ ≤ m⁻¹ := inv_anti₀ hm (hrm x hx)
    calc (‖r x‖)⁻¹ ≤ m⁻¹ := h1
      _ = 1 / m := by ring
      _ ≤ J ! * (J ! * 2 ^ (J + 1)) / m := by
        have h1 : (1 : ℝ) ≤ J ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
        have h2 : (1 : ℝ) ≤ 2 ^ (J + 1) := one_le_pow₀ (by norm_num)
        gcongr; nlinarith
  rw [hrinv, iteratedDerivWithin_const_mul_field, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hm]
  have key := comp_hi hU hf ht.uniqueDiffOn hft hg hx (D := max 1 (M / m) * D)
    (C := J ! * 2 ^ (J + 1)) (fun i hi1 hiJ => ?_) (fun i hi1 hiJ => ?_) hpos hj
  · calc m⁻¹ * ‖iteratedDerivWithin j (fun y => (f y)⁻¹) U x‖
        ≤ m⁻¹ * (j ! * (J ! * 2 ^ (J + 1)) * (max 1 (M / m) * D) ^ j) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ m⁻¹ * (J ! * (J ! * 2 ^ (J + 1)) * (max 1 (M / m) * D) ^ j) := by
          gcongr
      _ = _ := by rw [div_eq_inv_mul]; ring
  · rw [iteratedDerivWithin_const_mul_field, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hm]
    calc m⁻¹ * ‖iteratedDerivWithin i r U x‖ ≤ m⁻¹ * (M * D ^ i) :=
          mul_le_mul_of_nonneg_left (hrD x hx i hi1 hiJ) (by positivity)
      _ = (M / m) * D ^ i := by ring
      _ ≤ max 1 (M / m) ^ i * D ^ i := by
          gcongr
          calc M / m ≤ max 1 (M / m) := le_max_right _ _
            _ = max 1 (M / m) ^ 1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ hM1 hi1
      _ = _ := by rw [mul_pow]
  · rw [iteratedFDerivWithin_of_isOpen i ht (hft hx), norm_iteratedFDeriv_real_inv i (ht0 _ (hft hx))]
    have hy' : 1 / 2 < ‖f x‖ := hft hx
    have hy0 : 0 < ‖f x‖ := by linarith
    have h1 : ‖f x‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hy0 (by norm_num)]; linarith
    refine mul_le_mul (by exact_mod_cast Nat.factorial_le hiJ) ?_ (by positivity) (by positivity)
    calc ‖f x‖⁻¹ ^ (i + 1) ≤ 2 ^ (i + 1) := pow_le_pow_left₀ (by positivity) h1 _
      _ ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

end Goldbach1745928.V7.Spectral.NSP
