import Goldbach1745928.V7.Weight.BuchstabPGProf

/-!
# Convexity of `G(x) = ∫₂ˣ 𝒻` and the interval Jensen/chord bounds (eunha2, pair gain)
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

theorem profileLower_eq_pL (x : ℝ) : profileLower x = pL x := by
  rcases le_total 1 x with h | h
  · rw [pL_eq h]
  · rw [cert_profileLower_of_le_two (by linarith), pL, max_eq_right h,
      cert_profileLower_of_le_two (by norm_num)]

theorem continuous_profileLower : Continuous profileLower := by
  have : profileLower = pL := funext profileLower_eq_pL
  rw [this]; exact continuous_pL

theorem profileLower_mono' {x y : ℝ} (h : x ≤ y) : profileLower x ≤ profileLower y := by
  rw [profileLower_eq_pL, profileLower_eq_pL]; exact pL_mono h

theorem profileLower_nonneg_all (x : ℝ) : 0 ≤ profileLower x := cert_profileLower_nonneg' x

theorem pgG_hasDerivAt (x : ℝ) : HasDerivAt pgG (profileLower x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_profileLower.intervalIntegrable _ _)
    continuous_profileLower.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_profileLower.continuousAt

theorem continuous_pgG : Continuous pgG :=
  continuous_iff_continuousAt.2 fun x => (pgG_hasDerivAt x).continuousAt

theorem pgG_sub (a b : ℝ) : pgG b - pgG a = ∫ t in a..b, profileLower t := by
  unfold pgG
  rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
    (continuous_profileLower.intervalIntegrable _ _) (continuous_profileLower.intervalIntegrable _ _)]

theorem pgG_monotone : Monotone pgG := fun a b hab => by
  have := pgG_sub a b
  have : 0 ≤ ∫ t in a..b, profileLower t :=
    intervalIntegral.integral_nonneg hab fun t _ => profileLower_nonneg_all t
  linarith

theorem pgG_convex : ConvexOn ℝ univ pgG := by
  refine MonotoneOn.convexOn_of_deriv convex_univ continuous_pgG.continuousOn
    (fun x _ => (pgG_hasDerivAt x).differentiableAt.differentiableWithinAt) ?_
  intro a _ b _ hab
  rw [(pgG_hasDerivAt a).deriv, (pgG_hasDerivAt b).deriv]
  exact profileLower_mono' hab

/-- Tangent/monotone bounds: `G(n) + (t-n)·𝒻(n) ≤ G(t) ≤ G(n) + (t-n)·𝒻(m)` for `n ≤ t ≤ m`. -/
theorem pgG_point_bounds {n t m : ℝ} (hnt : n ≤ t) (htm : t ≤ m) :
    pgG n + (t - n) * profileLower n ≤ pgG t ∧ pgG t ≤ pgG n + (t - n) * profileLower m := by
  have e := pgG_sub n t
  have h1 : (t - n) * profileLower n ≤ ∫ s in n..t, profileLower s := by
    have := intervalIntegral.integral_mono_on hnt
      (intervalIntegrable_const : IntervalIntegrable (fun _ => profileLower n) volume n t)
      (continuous_profileLower.intervalIntegrable _ _)
      (fun s hs => profileLower_mono' hs.1)
    simpa [mul_comm] using this
  have h2 : (∫ s in n..t, profileLower s) ≤ (t - n) * profileLower m := by
    have := intervalIntegral.integral_mono_on hnt (continuous_profileLower.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => profileLower m) volume n t)
      (fun s hs => profileLower_mono' (hs.2.trans htm))
    simpa [mul_comm] using this
  constructor <;> linarith

/-! ## Jensen and chord on an interval -/

theorem convex_chord_le {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hφ : ConvexOn ℝ (Icc a b) φ)
    {t : ℝ} (ht : t ∈ Icc a b) : φ t ≤ φ a + (t - a) * (φ b - φ a) / (b - a) := by
  have hba : 0 < b - a := by linarith
  set l := (t - a) / (b - a)
  have hl0 : 0 ≤ l := div_nonneg (by linarith [ht.1]) hba.le
  have hl1 : l ≤ 1 := (div_le_one hba).2 (by linarith [ht.2])
  have e : t = (1 - l) • a + l • b := by
    simp only [smul_eq_mul, l]; field_simp; ring
  have := hφ.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
    (show (0:ℝ) ≤ 1 - l by linarith) hl0 (by ring)
  rw [← e] at this
  simp only [smul_eq_mul] at this
  calc φ t ≤ (1 - l) * φ a + l * φ b := this
    _ = φ a + (t - a) * (φ b - φ a) / (b - a) := by simp only [l]; field_simp; ring

theorem convex_integral_le_trap {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hφ : ConvexOn ℝ (Icc a b) φ)
    (hc : ContinuousOn φ (Icc a b)) : ∫ t in a..b, φ t ≤ (b - a) * (φ a + φ b) / 2 := by
  have hint : IntervalIntegrable φ volume a b := hc.intervalIntegrable_of_Icc hab.le
  have hmono := intervalIntegral.integral_mono_on hab.le hint
    (g := fun t => φ a + (t - a) * (φ b - φ a) / (b - a))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun t ht => convex_chord_le hab hφ ht)
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_id intervalIntegrable_const, integral_id,
    intervalIntegral.integral_const]
  have : b - a ≠ 0 := by linarith
  simp only [smul_eq_mul]
  field_simp; ring

theorem convex_integral_ge_mid {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hφ : ConvexOn ℝ (Icc a b) φ)
    (hc : ContinuousOn φ (Icc a b)) : (b - a) * φ ((a + b) / 2) ≤ ∫ t in a..b, φ t := by
  set m := (a + b) / 2
  have ham : a ≤ m := by simp only [m]; linarith
  have hmb : m ≤ b := by simp only [m]; linarith
  have hi : ∀ p q, a ≤ p → p ≤ q → q ≤ b → IntervalIntegrable φ volume p q := fun p q hp hpq hq =>
    (hc.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi a m le_rfl ham hmb)
    (hi m b ham hmb le_rfl)
  -- reflect the left half
  have hrefl : (∫ t in a..m, φ t) = ∫ t in m..b, φ (2 * m - t) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => φ t) (2 * m)]
    congr 1 <;> simp only [m] <;> ring
  have hi2 : IntervalIntegrable (fun t => φ (2 * m - t)) volume m b := by
    have h := (hi a m le_rfl ham hmb).comp_sub_left (2 * m)
    have e1 : 2 * m - a = b := by simp only [m]; ring
    have e2 : 2 * m - m = m := by ring
    rw [e1, e2] at h
    exact h.symm
  have hpt : ∀ t ∈ Icc m b, 2 * φ m ≤ φ t + φ (2 * m - t) := by
    intro t ht
    have h1 : t ∈ Icc a b := ⟨ham.trans ht.1, ht.2⟩
    have h2 : 2 * m - t ∈ Icc a b := ⟨by simp only [m] at ht ⊢; linarith [ht.2],
      by simp only [m] at ht ⊢; linarith [ht.1]⟩
    have := hφ.2 h1 h2 (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    have e : 1 / 2 * t + 1 / 2 * (2 * m - t) = m := by ring
    rw [e] at this
    linarith
  have hmono := intervalIntegral.integral_mono_on hmb intervalIntegrable_const
    ((hi m b ham hmb le_rfl).add hi2) hpt
  rw [intervalIntegral.integral_add (hi m b ham hmb le_rfl) hi2, intervalIntegral.integral_const,
    smul_eq_mul] at hmono
  have : b - m = (b - a) / 2 := by simp only [m]; ring
  rw [this] at hmono
  rw [← hsplit, hrefl]
  linarith

/-! ## Convexity of the composites -/

theorem pgG_comp_convex {h : ℝ → ℝ} {s : Set ℝ} (hh : ConvexOn ℝ s h) :
    ConvexOn ℝ s (fun t => pgG (h t)) := by
  refine ⟨hh.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := hh.2 hx hy ha hb hab
  have h2 := pgG_convex.2 (mem_univ (h x)) (mem_univ (h y)) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  exact (pgG_monotone h1).trans h2

theorem convexOn_affine (p q : ℝ) (s : Set ℝ) (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun t => p + q * t) :=
  ⟨hs, fun x _ y _ a b _ _ hab => by
    simp only [smul_eq_mul]; exact le_of_eq (by linear_combination (-p) * hab)⟩

/-- `u ↦ q₀/u + q₁` is convex on `u > 0` when `q₀ ≥ 0`. -/
theorem convexOn_inv_affine {q0 : ℝ} (q1 : ℝ) (hq : 0 ≤ q0) :
    ConvexOn ℝ (Ioi 0) (fun u => q0 / u + q1) := by
  have h := ((convexOn_zpow (𝕜 := ℝ) (-1)).smul hq).add_const q1
  refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
  have := h.2 hx hy ha hb hab
  simpa [div_eq_mul_inv, smul_eq_mul, zpow_neg, zpow_one] using this

end Goldbach1745928.V7.Weight
