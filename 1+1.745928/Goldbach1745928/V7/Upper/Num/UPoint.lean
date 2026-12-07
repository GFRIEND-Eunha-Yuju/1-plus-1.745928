import Goldbach1745928.V7.Sieve.Shape

/-! # Pointwise affine bounds for `𝔣` (the `U` cells)

* `vf_mono`: `𝔣` is monotone on all of `ℝ` (it vanishes on `(-∞, 2]`).
* `vf_le_T`: `𝔣(x) ≤ max 0 (T x)` with `T` the upper tangent at a grid point `s₀ > 2`
  (derivative enclosed in `[dl, du]`).
* `le_chord_of_convex`: a convex function lies below its chords.
* `vf_ge_chord`: `𝔣` (concave on `[2, ∞)`) lies above its chords. -/

namespace Goldbach1745928.V7.Upper.Num

open Set Sieve

theorem vf_mono {a b : ℝ} (hab : a ≤ b) : vf a ≤ vf b := by
  rcases le_or_gt a 2 with ha | ha
  · rw [vf_eq_zero ha]
    rcases le_or_gt b 0 with hb | hb
    · rw [vf_eq_zero (by linarith)]
    · exact vf_nonneg hb
  · exact monotoneOn_vf (show (0 : ℝ) < a by linarith) (show (0 : ℝ) < b by linarith) hab

/-- The upper tangent with derivative enclosure. -/
noncomputable def Ttan (fu0 s0 dl du x : ℝ) : ℝ := fu0 + dl * (x - s0) + (du - dl) * max 0 (x - s0)

theorem vf_le_T {s0 x fu0 dl du : ℝ} (hs0 : 2 < s0) (hfu : vf s0 ≤ fu0)
    (hdl : dl ≤ (vF (s0 - 1) - vf s0) / s0) (hdu : (vF (s0 - 1) - vf s0) / s0 ≤ du) :
    vf x ≤ max 0 (Ttan fu0 s0 dl du x) := by
  rcases le_or_gt x 2 with hx | hx
  · rw [vf_eq_zero hx]; exact le_max_left _ _
  refine le_trans ?_ (le_max_right _ _)
  set D := (vF (s0 - 1) - vf s0) / s0
  have hd := hasDerivAt_vf hs0
  have htan : vf x ≤ vf s0 + D * (x - s0) := by
    rcases lt_trichotomy x s0 with h | h | h
    · have := concaveOn_vf.le_slope_of_hasDerivAt (mem_Ici.2 hx.le) (mem_Ici.2 hs0.le) h hd
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      nlinarith
    · subst h; simp
    · have := concaveOn_vf.slope_le_of_hasDerivAt (mem_Ici.2 hs0.le) (mem_Ici.2 hx.le) h hd
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      nlinarith
  unfold Ttan
  rcases le_or_gt s0 x with h | h
  · rw [max_eq_right (by linarith)]
    have : D * (x - s0) ≤ du * (x - s0) := mul_le_mul_of_nonneg_right hdu (by linarith)
    nlinarith
  · rw [max_eq_left (by linarith)]
    have : D * (x - s0) ≤ dl * (x - s0) := mul_le_mul_of_nonpos_right hdl (by linarith)
    nlinarith

theorem convexOn_maxT {fu0 s0 dl du : ℝ} (h : dl ≤ du) :
    ConvexOn ℝ univ (fun x => max 0 (Ttan fu0 s0 dl du x)) := by
  have h1 : ConvexOn ℝ univ (fun x : ℝ => max 0 (x - s0)) :=
    (convexOn_const 0 convex_univ).sup ((convexOn_id convex_univ).sub (concaveOn_const s0 convex_univ))
  have h2 : ConvexOn ℝ univ (fun x : ℝ => (du - dl) * max 0 (x - s0)) := h1.smul (by linarith)
  have h3 : ConvexOn ℝ univ (fun x : ℝ => fu0 + dl * (x - s0)) := by
    refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
    simp only [smul_eq_mul]
    have : q = 1 - p := by linarith
    subst this; ring_nf; rfl
  exact (convexOn_const 0 convex_univ).sup (h3.add h2)

theorem le_chord_of_convex {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {a b x : ℝ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) : g x ≤ g a + (g b - g a) / (b - a) * (x - a) := by
  have hd : 0 < b - a := by linarith
  set p := (b - x) / (b - a)
  set q := (x - a) / (b - a)
  have hp : 0 ≤ p := div_nonneg (by linarith) hd.le
  have hq : 0 ≤ q := div_nonneg (by linarith) hd.le
  have hpq : p + q = 1 := by simp only [p, q]; field_simp; ring_nf
  have hx : p • a + q • b = x := by simp only [p, q, smul_eq_mul]; field_simp; ring
  have hc := hg.2 (mem_univ a) (mem_univ b) hp hq hpq
  rw [hx] at hc
  simp only [smul_eq_mul] at hc
  have e : g a + (g b - g a) / (b - a) * (x - a) = p * g a + q * g b := by
    simp only [p, q]; field_simp; ring
  rw [e]; exact hc

theorem vf_ge_chord {p q x flp flq : ℝ} (hp : 2 ≤ p) (hpq : p < q) (hx0 : p ≤ x) (hx1 : x ≤ q)
    (hl0 : flp ≤ vf p) (hl1 : flq ≤ vf q) :
    flp + (flq - flp) / (q - p) * (x - p) ≤ vf x := by
  have hd : 0 < q - p := by linarith
  set a := (q - x) / (q - p)
  set b := (x - p) / (q - p)
  have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hd.le
  have hab : a + b = 1 := by simp only [a, b]; field_simp; ring_nf
  have hy : a • p + b • q = x := by simp only [a, b, smul_eq_mul]; field_simp; ring
  have hc := concaveOn_vf.2 (x := p) (y := q) (mem_Ici.2 hp) (mem_Ici.2 (by linarith)) ha hb hab
  rw [hy] at hc
  simp only [smul_eq_mul] at hc
  have e : flp + (flq - flp) / (q - p) * (x - p) = a * flp + b * flq := by
    simp only [a, b]; field_simp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hl0 ha, mul_le_mul_of_nonneg_left hl1 hb]

end Goldbach1745928.V7.Upper.Num
