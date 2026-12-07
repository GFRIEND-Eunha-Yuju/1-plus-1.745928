import Goldbach1745928.V7.Lichtman.Prop52Statement

/-!
# `lem:rough-sw` helpers: the numerical inequalities

* `(log U)^A ≤ (2A)^A U^{1/2}`;
* the Rankin tail `4U exp(-log U/(2 log z₀)) (log z₀/c)^{24} ≪_{A,δ} U (log U)^{-A}`
  for `x^{3δ} ≤ U ≤ x`, since `log U / log z₀ ≥ 3δ (log log x)^3`.
-/

namespace Goldbach1745928.V7.Transfer.RoughSW

open Real Goldbach1745928.V7.Lichtman

theorem poly_cubic_le {a c s : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 ≤ s) :
    a * s - c * s ^ 3 ≤ a * (1 + a / c) := by
  by_cases h : c * s ^ 2 ≤ a
  · have h1 : s ^ 2 ≤ a / c := by rw [le_div_iff₀ hc]; linarith
    have h2 : s ≤ 1 + a / c := by nlinarith
    have h3 : 0 ≤ c * s ^ 3 := by positivity
    nlinarith
  · push Not at h
    have : a * s - c * s ^ 3 = s * (a - c * s ^ 2) := by ring
    rw [this]
    have h4 : s * (a - c * s ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs (by linarith)
    have : 0 ≤ a * (1 + a / c) := by positivity
    linarith

theorem logpow_le {U A : ℝ} (hU : 1 ≤ U) (hA : 0 < A) :
    Real.log U ^ A ≤ (2 * A) ^ A * U ^ (1 / 2 : ℝ) := by
  have hU0 : 0 < U := by linarith
  have hl0 : 0 ≤ Real.log U := Real.log_nonneg hU
  have h1 : Real.log U ≤ 2 * A * U ^ (1 / (2 * A)) := by
    have := Real.log_le_rpow_div hU0.le (show 0 < 1 / (2 * A) by positivity)
    rw [div_div_eq_mul_div, div_one] at this
    linarith [mul_comm (U ^ (1 / (2 * A))) (2 * A)]
  calc Real.log U ^ A ≤ (2 * A * U ^ (1 / (2 * A))) ^ A :=
        Real.rpow_le_rpow hl0 h1 hA.le
    _ = (2 * A) ^ A * U ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hU0.le]
        congr 2
        field_simp

/-- The Rankin tail constant. -/
noncomputable def tailK (δ c A : ℝ) : ℝ :=
  4 / (3 * δ * c) ^ 24 * Real.exp ((24 + A) * (1 + (24 + A) / (3 * δ / 2)))

theorem tail_numeric {δ c A x U : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hA : 0 < A)
    (hx : 1 ≤ Real.log (Real.log x)) (hU0 : 0 < U) (hU1 : 1 ≤ Real.log U) (hUx : U ≤ x)
    (hxU : x ^ (3 * δ) ≤ U) :
    4 * U * Real.exp (-(1 / 2 * Real.log U / Real.log (z0 x))) *
        (Real.log (z0 x) / c) ^ 24 ≤ tailK δ c A * U / Real.log U ^ A := by
  set ℓ := Real.log x with hℓdef
  set t := Real.log ℓ with htdef
  set lU := Real.log U with hlUdef
  set s := Real.log lU with hsdef
  have hx0 : 0 < x := lt_of_lt_of_le hU0 hUx
  have hℓ : lU ≤ ℓ := Real.log_le_log hU0 hUx
  have hℓ1 : 1 ≤ ℓ := le_trans hU1 hℓ
  have h3δ : 3 * δ * ℓ ≤ lU := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hxU
    rwa [Real.log_rpow hx0] at this
  have hs0 : 0 ≤ s := Real.log_nonneg hU1
  have hst : s ≤ t := Real.log_le_log (by linarith) hℓ
  have hz : Real.log (z0 x) = ℓ / t ^ 3 := by
    unfold z0; rw [Real.log_rpow hx0]; ring
  have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ hx
  have ht3' : 0 < t ^ 3 := by linarith
  have hlz0 : 0 < ℓ / t ^ 3 := by positivity
  have hlz_le : ℓ / t ^ 3 ≤ lU / (3 * δ) := by
    rw [div_le_div_iff₀ ht3' (by positivity)]
    nlinarith
  have hexp : 3 * δ / 2 * s ^ 3 ≤ 1 / 2 * lU / (ℓ / t ^ 3) := by
    rw [div_div_eq_mul_div, le_div_iff₀ (by linarith)]
    have : s ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hs0 hst 3
    nlinarith [mul_le_mul_of_nonneg_right h3δ ht3'.le, mul_le_mul_of_nonneg_left this
      (by positivity : (0 : ℝ) ≤ 3 * δ * ℓ)]
  have hlUe : lU = Real.exp s := (Real.exp_log (by linarith)).symm
  have hpow : lU ^ A = Real.exp (s * A) := by rw [Real.rpow_def_of_pos (by linarith)]
  have h24 : lU ^ (24 : ℕ) = Real.exp (24 * s) := by
    rw [hlUe, ← Real.exp_nat_mul]; norm_num
  rw [hz]
  have step1 : 4 * U * Real.exp (-(1 / 2 * lU / (ℓ / t ^ 3))) * (ℓ / t ^ 3 / c) ^ 24 ≤
      4 * U * Real.exp (-(3 * δ / 2 * s ^ 3)) * (lU / (3 * δ) / c) ^ 24 := by
    gcongr
  refine step1.trans (le_of_eq_of_le
    (b := 4 / (3 * δ * c) ^ 24 * U * Real.exp (24 * s - 3 * δ / 2 * s ^ 3)) ?_ ?_)
  · rw [div_div, div_pow, h24, Real.exp_sub]
    rw [show Real.exp (-(3 * δ / 2 * s ^ 3)) = 1 / Real.exp (3 * δ / 2 * s ^ 3) by
      rw [Real.exp_neg]; ring]
    field_simp
  · unfold tailK
    rw [hpow]
    rw [show 4 / (3 * δ * c) ^ 24 * Real.exp ((24 + A) * (1 + (24 + A) / (3 * δ / 2))) * U /
        Real.exp (s * A) = 4 / (3 * δ * c) ^ 24 * U *
        Real.exp ((24 + A) * (1 + (24 + A) / (3 * δ / 2)) - s * A) by
      rw [Real.exp_sub]; ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have := poly_cubic_le (a := 24 + A) (c := 3 * δ / 2) (by linarith) (by positivity) hs0
    nlinarith

theorem eventually_x {δ : ℝ} (hδ : 0 < δ) (T : ℝ) : ∃ X₀ : ℝ, ∀ x, X₀ ≤ x →
    1 ≤ Real.log (Real.log x) ∧ 2 * Real.log (Real.log x) ^ 3 ≤ Real.log x ∧
      T ≤ 3 * δ * Real.log x ∧ 1 ≤ x := by
  have hlog := Real.tendsto_log_atTop
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Real.log (Real.log x) :=
    (hlog.comp hlog).eventually (Filter.eventually_ge_atTop _)
  have hO := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / 2) (by norm_num)
  have h2' : ∀ᶠ L : ℝ in Filter.atTop, 2 * Real.log L ^ 3 ≤ L := by
    filter_upwards [hO, Filter.eventually_ge_atTop 0] with L hL hL0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg hL0] at hL
    have := le_abs_self (Real.log L ^ 3)
    linarith
  have h2 := hlog.eventually h2'
  have h3 := hlog.eventually (Filter.eventually_ge_atTop (T / (3 * δ)))
  obtain ⟨X₀, hX⟩ := Filter.eventually_atTop.mp
    (h1.and (h2.and (h3.and (Filter.eventually_ge_atTop (1 : ℝ)))))
  refine ⟨X₀, fun x hx => ?_⟩
  obtain ⟨a, b, c, d⟩ := hX x hx
  refine ⟨a, b, ?_, d⟩
  rw [div_le_iff₀ (by positivity)] at c
  linarith

theorem z0_facts {x : ℝ} (hx1 : 1 ≤ Real.log (Real.log x))
    (hx2 : 2 * Real.log (Real.log x) ^ 3 ≤ Real.log x) (hx : 1 ≤ x) :
    2 ≤ Real.log (z0 x) ∧ 3 ≤ z0 x ∧ Real.log (z0 x) ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  set t := Real.log (Real.log x)
  have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ hx1
  have hz : Real.log (z0 x) = Real.log x / t ^ 3 := by
    unfold z0; rw [Real.log_rpow hx0]; ring
  have hl : 2 ≤ Real.log (z0 x) := by
    rw [hz, le_div_iff₀ (by linarith)]; linarith
  refine ⟨hl, ?_, ?_⟩
  · have hz0 : 0 < z0 x := Real.rpow_pos_of_pos hx0 _
    rw [← Real.exp_log hz0]
    calc (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp 1
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
      _ ≤ _ := Real.exp_le_exp.mpr hl
  · rw [hz]
    exact div_le_self (by linarith) ht3

end Goldbach1745928.V7.Transfer.RoughSW
