import Goldbach1745928.V7.Sieve.Shape

/-! # Pointwise affine bounds for `𝓕` from convexity

* `vF_ge_secant`: for `1 ≤ a < s ≤ x`, `𝓕(x) ≥ 𝓕(s) + σ (x - s)` with `σ` any lower bound of the
  slope of the secant on `[a, s]`; with rational enclosures `Fl ≤ 𝓕(s)`, `𝓕(a) ≤ Fu`.
* `vF_le_chord`: for `1 ≤ x₀ < x₁` and `y ∈ [x₀, x₁]`, `𝓕(y)` is below the chord through upper
  values at the endpoints. -/

namespace Goldbach1745928.V7.Upper.Num

open Set Sieve

theorem vF_ge_secant {a s x Fl Fu : ℝ} (ha : 1 ≤ a) (has : a < s) (hsx : s ≤ x)
    (hFl : Fl ≤ vF s) (hFu : vF a ≤ Fu) :
    Fl + (Fl - Fu) / (s - a) * (x - s) ≤ vF x := by
  have hsa : 0 < s - a := by linarith
  have hσ : (Fl - Fu) / (s - a) ≤ (vF s - vF a) / (s - a) :=
    div_le_div_of_nonneg_right (by linarith) hsa.le
  rcases hsx.lt_or_eq with hlt | heq
  · have hm := convexOn_vF.slope_mono_adjacent (x := a) (y := s) (z := x) (mem_Ici.2 ha)
      (mem_Ici.2 (by linarith)) has hlt
    have hxs : 0 < x - s := by linarith
    have : (vF s - vF a) / (s - a) * (x - s) ≤ vF x - vF s := by
      rw [le_div_iff₀ hxs] at hm; linarith [hm]
    nlinarith
  · subst heq; simp; exact hFl

theorem vF_le_chord {x0 x1 y Fu0 Fu1 : ℝ} (h0 : 1 ≤ x0) (h01 : x0 < x1) (hy0 : x0 ≤ y)
    (hy1 : y ≤ x1) (hu0 : vF x0 ≤ Fu0) (hu1 : vF x1 ≤ Fu1) :
    vF y ≤ Fu0 + (Fu1 - Fu0) / (x1 - x0) * (y - x0) := by
  have hd : 0 < x1 - x0 := by linarith
  set a := (x1 - y) / (x1 - x0)
  set b := (y - x0) / (x1 - x0)
  have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hd.le
  have hab : a + b = 1 := by simp only [a, b]; field_simp; ring_nf
  have hy : a • x0 + b • x1 = y := by simp only [a, b, smul_eq_mul]; field_simp; ring
  have hc := convexOn_vF.2 (x := x0) (y := x1) (mem_Ici.2 h0) (mem_Ici.2 (by linarith)) ha hb hab
  rw [hy] at hc
  simp only [smul_eq_mul] at hc
  have e : Fu0 + (Fu1 - Fu0) / (x1 - x0) * (y - x0) = a * Fu0 + b * Fu1 := by
    simp only [a, b]; field_simp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hu0 ha, mul_le_mul_of_nonneg_left hu1 hb]

/-- Tangent line of the convex `𝓕` at `s₀ > 1`, with the derivative
`D = (𝔣(s₀-1) - 𝓕(s₀))/s₀` enclosed in `[dl, du]`. -/
theorem vF_ge_tangent {s0 x Xm Fl dl du : ℝ} (hs0 : 1 < s0) (hXm : 1 ≤ Xm) (hx : Xm ≤ x)
    (hFl : Fl ≤ vF s0) (hdl : dl ≤ (vf (s0 - 1) - vF s0) / s0)
    (hdu : (vf (s0 - 1) - vF s0) / s0 ≤ du) :
    Fl - (du - dl) * max 0 (s0 - Xm) + dl * (x - s0) ≤ vF x := by
  set D := (vf (s0 - 1) - vF s0) / s0
  have hd := hasDerivAt_vF_gen hs0
  have hx1 : 1 ≤ x := hXm.trans hx
  have htan : vF s0 + D * (x - s0) ≤ vF x := by
    rcases lt_trichotomy x s0 with h | h | h
    · have := convexOn_vF.slope_le_of_hasDerivAt (mem_Ici.2 hx1) (mem_Ici.2 hs0.le) h hd
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      nlinarith
    · subst h; simp
    · have := convexOn_vF.le_slope_of_hasDerivAt (mem_Ici.2 hs0.le) (mem_Ici.2 hx1) h hd
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      nlinarith
  have hm : (D - dl) * (x - s0) ≥ -((du - dl) * max 0 (s0 - Xm)) := by
    have h1 : 0 ≤ D - dl := by linarith
    have h2 : D - dl ≤ du - dl := by linarith
    have h3 : 0 ≤ max 0 (s0 - Xm) := le_max_left _ _
    have h4 : s0 - x ≤ max 0 (s0 - Xm) := (by linarith : s0 - x ≤ s0 - Xm).trans (le_max_right _ _)
    rcases le_or_gt s0 x with h | h
    · have : 0 ≤ (D - dl) * (x - s0) := mul_nonneg h1 (by linarith)
      have : 0 ≤ (du - dl) * max 0 (s0 - Xm) := mul_nonneg (by linarith) h3
      linarith
    · have a1 : (D - dl) * (s0 - x) ≤ (du - dl) * (s0 - x) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      have a2 : (du - dl) * (s0 - x) ≤ (du - dl) * max 0 (s0 - Xm) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      nlinarith
  nlinarith

/-- The pointwise minorant of the `G₄` numerator. -/
theorem g4_num_ge {T3 T4 S l lam t3 Xm s0 x0 x1 Fl0 dl du Fu0 Fu1 : ℝ} (ht3 : 0 < t3)
    (hT3 : T3 ≤ l) (hlam : lam ≤ T4) (hB3 : 1 ≤ (T3 - S) / t3)
    (hXm : 1 ≤ Xm) (hs0 : 1 < s0) (hX : Xm ≤ (l - S) / t3)
    (hx0 : 1 ≤ x0) (hx01 : x0 < x1) (hy0 : x0 ≤ (lam - S) / t3) (hy1 : (lam - S) / t3 ≤ x1)
    (hFl0 : Fl0 ≤ vF s0) (hdl : dl ≤ (vf (s0 - 1) - vF s0) / s0)
    (hdu : (vf (s0 - 1) - vF s0) / s0 ≤ du) (hFu0 : vF x0 ≤ Fu0) (hFu1 : vF x1 ≤ Fu1) :
    Fl0 - (du - dl) * max 0 (s0 - Xm) + dl * ((l - S) / t3 - s0) -
        (Fu0 + (Fu1 - Fu0) / (x1 - x0) * ((lam - S) / t3 - x0)) ≤
      vF ((T3 - S) / t3) - vF ((T4 - S) / t3) := by
  have e1 : vF ((l - S) / t3) ≤ vF ((T3 - S) / t3) :=
    antitoneOn_vF (show (0 : ℝ) < (T3 - S) / t3 by linarith)
      (show (0 : ℝ) < (l - S) / t3 by
        have : (T3 - S) / t3 ≤ (l - S) / t3 := div_le_div_of_nonneg_right (by linarith) ht3.le
        linarith) (div_le_div_of_nonneg_right (by linarith) ht3.le)
  have e2 : vF ((T4 - S) / t3) ≤ vF ((lam - S) / t3) :=
    antitoneOn_vF (show (0 : ℝ) < (lam - S) / t3 by linarith)
      (show (0 : ℝ) < (T4 - S) / t3 by
        have : (lam - S) / t3 ≤ (T4 - S) / t3 := div_le_div_of_nonneg_right (by linarith) ht3.le
        linarith) (div_le_div_of_nonneg_right (by linarith) ht3.le)
  have e3 := vF_ge_tangent hs0 hXm hX hFl0 hdl hdu
  have e4 := vF_le_chord hx0 hx01 hy0 hy1 hFu0 hFu1
  linarith

end Goldbach1745928.V7.Upper.Num
