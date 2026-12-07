import Goldbach1745928.V7.Spectral.LargeSieveNSPIter

/-!
# Discrete non-stationary phase: the Abel denominator (spec1, leaf L4b)

`norm_cexp_sub_one_ge`: `y ∈ [k+δ, k+1-δ]` (`k ∈ ℤ`) ⇒ `‖e(y) - 1‖ ≥ 4δ`.
`rDen_inv_sym`: derivative bounds `‖α^{(i)}‖ ≤ T D^i` (`1 ≤ i ≤ J`) on
`α x = Ψ (x+1) - Ψ x` and `‖rDen Ψ‖ ≥ m` give `1/rDen Ψ ∈ SymOn` with size `≍ 1/m` and scale
`≍ max 1 ((T + T^J)/m) · D`.
-/

namespace Goldbach1745928.V7.Spectral.NSP

open Nat

theorem norm_cexp_sub_one_ge {y δ : ℝ} {k : ℤ} (hδ : 0 ≤ δ) (h1 : k + δ ≤ y)
    (h2 : y ≤ k + 1 - δ) :
    4 * δ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * y) - 1‖ := by
  have he : Complex.exp (2 * Real.pi * Complex.I * y) =
      Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) := by congr 1; push_cast; ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * y / 2 =
    Real.pi * (y - k) + k * Real.pi by ring, Real.sin_add_int_mul_pi, norm_mul, norm_mul,
    norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  set t := y - k
  have ht0 : δ ≤ t := by simp only [t]; linarith
  have ht1 : t ≤ 1 - δ := by simp only [t]; linarith
  have key : 2 * δ ≤ |Real.sin (Real.pi * t)| := by
    rcases le_total t (1 / 2) with h | h
    · have := Real.mul_le_sin (x := Real.pi * t) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
      have hp : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
      rw [hp] at this
      exact (by linarith : 2 * δ ≤ 2 * t).trans (this.trans (le_abs_self _))
    · have hs : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
        rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
      have := Real.mul_le_sin (x := Real.pi * (1 - t)) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
      have hp : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp
      rw [hp, ← hs] at this
      exact (by linarith : 2 * δ ≤ 2 * (1 - t)).trans (this.trans (le_abs_self _))
  linarith

/-- `exp_hi` without `T ≤ 1`. -/
theorem exp_hi' {J : ℕ} {U : Set ℝ} (hU : IsOpen U) {T D : ℝ} (hT0 : 0 < T) (hD : 0 ≤ D)
    {α : ℝ → ℝ} (hα : ContDiffOn ℝ J α U) {x : ℝ} (hx : x ∈ U)
    (hαD : ∀ i, 1 ≤ i → i ≤ J → ‖iteratedDerivWithin i α U x‖ ≤ T * D ^ i)
    {n : ℕ} (hn1 : 1 ≤ n) (hnJ : n ≤ J) :
    ‖iteratedDerivWithin n (fun y => Complex.exp (2 * Real.pi * Complex.I * α y)) U x‖ ≤
      n ! * ((T + T ^ J) * (2 * Real.pi) ^ J) * D ^ n := by
  rcases le_total T 1 with hT1 | hT1
  · refine (exp_hi hU hT0 hT1 hα hx hαD hn1 hnJ).trans ?_
    gcongr; linarith [pow_pos hT0 J]
  · have h := exp_hi hU one_pos le_rfl hα hx (D := T * D) (fun i hi1 hiJ => by
      refine (hαD i hi1 hiJ).trans ?_
      rw [one_mul, mul_pow]; gcongr
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ i := pow_le_pow_right₀ hT1 hi1) hn1 hnJ
    refine h.trans ?_
    have : T ^ n ≤ T ^ J := pow_le_pow_right₀ hT1 hnJ
    have h2 : 0 ≤ (2 * Real.pi) ^ J := by positivity
    have : T ^ n * D ^ n * (2 * Real.pi) ^ J ≤ (T + T ^ J) * (2 * Real.pi) ^ J * D ^ n := by
      have := mul_le_mul_of_nonneg_right this (mul_nonneg h2 (pow_nonneg hD n))
      have h3 : 0 ≤ T * ((2 * Real.pi) ^ J * D ^ n) := by positivity
      nlinarith
    calc _ = (n ! : ℝ) * (T ^ n * D ^ n * (2 * Real.pi) ^ J) := by ring
      _ ≤ n ! * ((T + T ^ J) * (2 * Real.pi) ^ J * D ^ n) := by gcongr
      _ = _ := by ring

theorem rDen_inv_sym {J : ℕ} {U : Set ℝ} (hU : IsOpen U) {T D m : ℝ} (hD : 0 ≤ D)
    (hT0 : 0 < T) (hm : 0 < m) {Ψ : ℝ → ℝ}
    (hα : ContDiffOn ℝ J (fun x => Ψ (x + 1) - Ψ x) U)
    (hαD : ∀ x ∈ U, ∀ i, 1 ≤ i → i ≤ J →
      ‖iteratedDerivWithin i (fun x => Ψ (x + 1) - Ψ x) U x‖ ≤ T * D ^ i)
    (hrm : ∀ x ∈ U, m ≤ ‖rDen Ψ x‖) :
    SymOn J U (J ! * (J ! * 2 ^ (J + 1)) / m)
      (max 1 (J ! * ((T + T ^ J) * (2 * Real.pi) ^ J) / m) * D) (fun x => (rDen Ψ x)⁻¹) := by
  set α : ℝ → ℝ := fun x => Ψ (x + 1) - Ψ x
  have hr : rDen Ψ = fun x => -1 + Complex.exp (2 * Real.pi * Complex.I * α x) := by
    funext x; simp only [rDen, α]; push_cast; ring
  have hce : ContDiffOn ℝ J (fun x => Complex.exp (2 * Real.pi * Complex.I * α x)) U :=
    (Complex.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hα)))
  refine SymOn.inv_hi hU hD hm ?_ hrm (fun x hx i hi1 hiJ => ?_)
  · rw [hr]; exact contDiffOn_const.add hce
  · rw [hr, iteratedDerivWithin_const_add (by omega)]
    refine (exp_hi' hU hT0 hD hα hx (hαD x hx) hi1 hiJ).trans ?_
    gcongr

end Goldbach1745928.V7.Spectral.NSP
