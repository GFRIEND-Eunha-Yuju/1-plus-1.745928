import Goldbach1745928.V7.Weight.BuchstabRootG2Tab
import Goldbach1745928.V7.Weight.BuchstabRootDefs

/-!
# `rootG2`: exact `y`-integration on strips (eunha2)

For `x` in a strip `[x₀,x₁]` and `y` in a piece `[a,b]` on which `level2 x y − x − y ≥ Rn + cn·y`
(a branch of `v(x+y)`) and `level1 x − x ≤ Ro`, the integrand satisfies
`rootK2 x y ≥ [𝒻(Rn/y + cn) − 𝒻(Ro/y − 1)]/(x₁ y²)`, whose `y`-integral is
`([Γ(Rn/a+cn) − Γ(Rn/b+cn)]/Rn − [Γ(Ro/a−1) − Γ(Ro/b−1)]/Ro)/x₁` (`Γ = pgG`).
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral
open scoped Classical

/-! ## FTC for `𝒻(R/y + c)/y²` -/

theorem g2_ftc {R c a b : ℝ} (hR : R ≠ 0) (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, profileLower (R / y + c) / y ^ 2 = (pgG (R / a + c) - pgG (R / b + c)) / R := by
  have hpos : ∀ y ∈ uIcc a b, 0 < y := fun y hy => by
    rw [uIcc_of_le hab] at hy; linarith [hy.1]
  have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun y => -pgG (R / y + c) / R)
      (profileLower (R / y + c) / y ^ 2) y := by
    intro y hy
    have hy0 := (hpos y hy).ne'
    have h1 : HasDerivAt (fun y : ℝ => R / y + c) (R * (-(y ^ 2)⁻¹)) y := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv hy0).const_mul R).add_const c
    have h2 := (pgG_hasDerivAt (R / y + c)).comp y h1
    have h3 := h2.neg.div_const R
    have e : -(profileLower (R / y + c) * (R * -(y ^ 2)⁻¹)) / R =
        profileLower (R / y + c) / y ^ 2 := by field_simp
    rw [e] at h3
    exact h3
  have hint : IntervalIntegrable (fun y => profileLower (R / y + c) / y ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    have hy0 := (hpos y hy).ne'
    exact ((continuous_profileLower.continuousAt.comp
      ((continuousAt_const.div continuousAt_id hy0).add continuousAt_const)).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hy0)).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hd hint]
  ring

/-! ## Branch bounds for the caps -/

theorem g2_capV1_le (t : ℝ) : capV1 t ≤ (1 + t) / 2 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem g2_level2_ge (x y : ℝ) : capV1 (x + y) ≤ level2 x y :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem g2_level1_le_level2 (x y : ℝ) : level1 x ≤ level2 x y :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- `level1 x − x ≤ max((1−x₀)/2, A(x₀) − x₀)` for `x ≥ x₀ ≥ 0`. -/
theorem g2_level1 {x x0 : ℝ} (h0 : 0 ≤ x0) (hx : x0 ≤ x) :
    level1 x - x ≤ max ((1 - x0) / 2)
      (min (min ((66 - 34 * x0) / 107) (153 / 256 - 3 * x0 / 8)) (1 - 2 * x0) - x0) := by
  unfold level1 capW psi
  have hv := g2_capV1_le x
  have hA : min (min ((66 - 34 * x) / 107) (153 / 256 - 3 * x / 8)) (1 - 2 * x) ≤
      min (min ((66 - 34 * x0) / 107) (153 / 256 - 3 * x0 / 8)) (1 - 2 * x0) :=
    min_le_min (min_le_min (by linarith) (by linarith)) (by linarith)
  split_ifs with h
  · rcases le_total (capV1 x) (min (min ((66 - 34 * x) / 107) (153 / 256 - 3 * x / 8))
      (1 - 2 * x)) with h' | h'
    · rw [max_eq_right h']; exact (by linarith : _ ≤ _).trans (le_max_right _ _)
    · rw [max_eq_left h']; exact (by linarith : _ ≤ _).trans (le_max_left _ _)
  · rcases le_total (capV1 x) 0 with h' | h'
    · rw [max_eq_right h']; exact (by linarith : _ ≤ _).trans (le_max_left _ _)
    · rw [max_eq_left h']; exact (by linarith : _ ≤ _).trans (le_max_left _ _)

/-- Branch 1 of `v(x+y)`: `x₁ + y ≤ 25/128`. -/
theorem g2_branch1 {x x1 y : ℝ} (hx : x ≤ x1) (hy : x1 + y ≤ 25 / 128) :
    (1 - x1) / 2 + (-1 / 2) * y ≤ level2 x y - x - y := by
  have h := g2_level2_ge x y
  have hv : (1 - x1) / 2 + (-1 / 2) * y + x + y ≤ capV1 (x + y) := by
    unfold capV1
    refine le_min (le_min ?_ ?_) ?_ <;> linarith
  linarith

/-- Branch 2 of `v(x+y)`: `x₁ + y ≥ 25/128`. -/
theorem g2_branch2 {x x1 y : ℝ} (hx : x ≤ x1) (hy : 25 / 128 ≤ x1 + y) :
    (57 / 64 - 5 * x1 / 2) + (-5 / 2) * y ≤ level2 x y - x - y := by
  have h := g2_level2_ge x y
  have hv : (57 / 64 - 5 * x1 / 2) + (-5 / 2) * y + x + y ≤ capV1 (x + y) := by
    unfold capV1
    refine le_min (le_min ?_ ?_) ?_ <;> linarith
  linarith

/-! ## Measurability and bounds -/

section meas
variable {X : Type*} [MeasurableSpace X]

theorem g2_meas_level1 {a : X → ℝ} (ha : Measurable a) : Measurable fun x => level1 (a x) :=
  (continuous_capV1.measurable.comp ha).max (measurable_capW ha ha ha)

theorem g2_meas_level2 {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => level2 (a x) (b x) := by
  unfold level2
  exact ((g2_meas_level1 ha).max (continuous_capV1.measurable.comp hb)).max
    ((continuous_capV1.measurable.comp (ha.add hb)).max (measurable_capW ha hb hb))

theorem g2_meas_rootK2 {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => rootK2 (a x) (b x) := by
  unfold rootK2
  exact Measurable.ite
    (measurableSet_lt (((ha.add (hb.const_mul 3)).add_const _)) (g2_meas_level2 ha hb))
    (((continuous_pL.measurable.comp ((((g2_meas_level2 ha hb).sub ha).sub hb).div hb)).sub
      (continuous_pL.measurable.comp ((((g2_meas_level1 ha).sub ha).sub hb).div hb))).div
      (hb.mul (ha.mul hb))) measurable_const

end meas

theorem g2_rootK2_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ rootK2 x y := by
  unfold rootK2
  split_ifs
  · refine div_nonneg (sub_nonneg.mpr (pL_mono (div_le_div_of_nonneg_right ?_ hy.le)))
      (by positivity)
    linarith [g2_level1_le_level2 x y]
  · exact le_rfl

theorem g2_rootK2_abs {x y : ℝ} (hx : hRoot ≤ x) (hy : hRoot ≤ y) :
    |rootK2 x y| ≤ profC / (hRoot * (hRoot * hRoot)) := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hx0 : 0 < x := hh.trans_le hx
  have hy0 : 0 < y := hh.trans_le hy
  rw [abs_of_nonneg (g2_rootK2_nonneg hx0 hy0)]
  unfold rootK2
  split_ifs
  · have h1 := pL_bounds ((level2 x y - x - y) / y)
    have h2 := pL_bounds ((level1 x - x - y) / y)
    have hd : hRoot * (hRoot * hRoot) ≤ y * (x * y) :=
      mul_le_mul hy (mul_le_mul hx hy hh.le hx0.le) (by positivity) hy0.le
    calc _ ≤ profC / (y * (x * y)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by positivity) hd
  · exact div_nonneg (by linarith [pL_bounds 0]) (by positivity)

theorem g2_K2_int {x a b : ℝ} (hx : hRoot ≤ x) (ha : hRoot ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y => rootK2 x y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hm : Measurable fun y => rootK2 x y := g2_meas_rootK2 measurable_const measurable_id
  refine Measure.integrableOn_of_bounded (M := profC / (hRoot * (hRoot * hRoot)))
    measure_Icc_lt_top.ne hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_)
  rw [Real.norm_eq_abs]
  exact g2_rootK2_abs hx (ha.trans hy.1)

/-! ## Pointwise and piece bounds -/

theorem g2_pt {x x1 y Rn cn Ro : ℝ} (hxpos : 0 < x) (hx : x ≤ x1) (hy : hRoot ≤ y)
    (hn : Rn + cn * y ≤ level2 x y - x - y) (ho : level1 x - x ≤ Ro)
    (hpos : 2 + 1 / 1000 ≤ Rn / y + cn) :
    (profileLower (Rn / y + cn) - profileLower (Ro / y - 1)) / y ^ 2 / x1 ≤ rootK2 x y := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hy0 : 0 < y := hh.trans_le hy
  have hx1 : 0 < x1 := hxpos.trans_le hx
  have e1 : Rn / y + cn = (Rn + cn * y) / y := by field_simp
  have e2 : Ro / y - 1 = (Ro - y) / y := by field_simp
  have hsn : Rn / y + cn ≤ (level2 x y - x - y) / y := by
    rw [e1]; exact div_le_div_of_nonneg_right hn hy0.le
  have hso : (level1 x - x - y) / y ≤ Ro / y - 1 := by
    rw [e2]; exact div_le_div_of_nonneg_right (by linarith) hy0.le
  have hP : rootPos2 x y := by
    have : (2 + 1 / 1000) * y ≤ Rn + cn * y := by
      rw [e1, le_div_iff₀ hy0] at hpos; linarith
    have hδ : δRoot < y / 1000 := by
      have : (1 : ℝ) / 500 / 1000 ≤ y / 1000 := by unfold hRoot at hy; linarith
      norm_num [δRoot] at this ⊢; linarith
    show x + 3 * y + δRoot < level2 x y
    linarith
  unfold rootK2
  rw [if_pos hP]
  rw [profileLower_eq_pL, profileLower_eq_pL]
  have m1 := pL_mono hsn
  have m2 := pL_mono hso
  have hB : 0 ≤ pL ((level2 x y - x - y) / y) - pL ((level1 x - x - y) / y) := by
    have := pL_mono (div_le_div_of_nonneg_right
      (by linarith [g2_level1_le_level2 x y] : level1 x - x - y ≤ level2 x y - x - y) hy0.le)
    linarith
  rcases le_total (pL (Rn / y + cn) - pL (Ro / y - 1)) 0 with hb | hb
  · have : (pL (Rn / y + cn) - pL (Ro / y - 1)) / y ^ 2 / x1 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hb (by positivity)) hx1.le
    exact this.trans (div_nonneg hB (by positivity))
  · have hd : y * (x * y) ≤ y ^ 2 * x1 := by nlinarith
    calc (pL (Rn / y + cn) - pL (Ro / y - 1)) / y ^ 2 / x1
        = (pL (Rn / y + cn) - pL (Ro / y - 1)) / (y ^ 2 * x1) := by rw [div_div]
      _ ≤ (pL (Rn / y + cn) - pL (Ro / y - 1)) / (y * (x * y)) :=
          div_le_div_of_nonneg_left hb (by positivity) hd
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem g2_piece {x x1 a b Rn cn Ro : ℝ} (hxh : hRoot ≤ x) (hx : x ≤ x1) (ha : hRoot ≤ a)
    (hab : a ≤ b) (hRn : 0 < Rn) (hRo : 0 < Ro)
    (hn : ∀ y ∈ Icc a b, Rn + cn * y ≤ level2 x y - x - y) (ho : level1 x - x ≤ Ro)
    (hpos : 2 + 1 / 1000 ≤ Rn / b + cn) :
    ((pgG (Rn / a + cn) - pgG (Rn / b + cn)) / Rn - (pgG (Ro / a - 1) - pgG (Ro / b - 1)) / Ro)
      / x1 ≤ ∫ y in a..b, rootK2 x y := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have ha0 : 0 < a := hh.trans_le ha
  have hxpos : 0 < x := hh.trans_le hxh
  have hpos' : ∀ y ∈ Icc a b, 2 + 1 / 1000 ≤ Rn / y + cn := fun y hy => by
    have : Rn / b ≤ Rn / y := div_le_div_of_nonneg_left hRn.le (ha0.trans_le hy.1) hy.2
    linarith
  have hcont : ∀ R c : ℝ, IntervalIntegrable (fun y => profileLower (R / y + c) / y ^ 2) volume a b :=
    fun R c => by
      apply ContinuousOn.intervalIntegrable
      intro y hy
      rw [uIcc_of_le hab] at hy
      have hy0 : y ≠ 0 := (ha0.trans_le hy.1).ne'
      exact ((continuous_profileLower.continuousAt.comp
        ((continuousAt_const.div continuousAt_id hy0).add continuousAt_const)).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 hy0)).continuousWithinAt
  have hc2 : IntervalIntegrable (fun y => profileLower (Ro / y - 1) / y ^ 2) volume a b := by
    simpa [sub_eq_add_neg] using hcont Ro (-1)
  have eL : ((pgG (Rn / a + cn) - pgG (Rn / b + cn)) / Rn - (pgG (Ro / a - 1) - pgG (Ro / b - 1)) / Ro)
      / x1 = ∫ y in a..b, (profileLower (Rn / y + cn) - profileLower (Ro / y - 1)) / y ^ 2 / x1 := by
    have h1 := g2_ftc (c := cn) hRn.ne' ha0 hab
    have h2 : ∫ y in a..b, profileLower (Ro / y - 1) / y ^ 2 =
        (pgG (Ro / a - 1) - pgG (Ro / b - 1)) / Ro := by
      simpa [sub_eq_add_neg] using g2_ftc (R := Ro) (c := -1) hRo.ne' ha0 hab
    rw [intervalIntegral.integral_div, ← h1, ← h2,
      ← intervalIntegral.integral_sub (hcont Rn cn) hc2]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    ring
  rw [eL]
  refine intervalIntegral.integral_mono_on hab ?_ (g2_K2_int hxh ha hab) fun y hy =>
    g2_pt hxpos hx (ha.trans hy.1) (hn y hy) ho (hpos' y hy)
  have := ((hcont Rn cn).sub hc2).div_const x1
  refine this.congr fun y _ => ?_
  show _ = _; ring

end Goldbach1745928.V7.Weight
