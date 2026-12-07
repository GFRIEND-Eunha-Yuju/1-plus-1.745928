import Goldbach1745928.V7.Weight.BuchstabS3GainCell

/-!
# `S₃` gain certificate: `s3Gain ≥ 0.0038357` (eunha2)

Grid `35 × 60` on `[α, d₀] × [11/200, α]` (prototype `scripts_eunha2/s3gain_rig.py 35 60`).
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set intervalIntegral

def s3X0 : ℚ := 9 / 100
def s3DX : ℚ := (25 / 128 - 9 / 100) / 35
def s3Y0 : ℚ := 11 / 200
def s3DY : ℚ := (9 / 100 - 11 / 200) / 60

def s3Strip (i : ℕ) : ℚ :=
  ∑ j ∈ Finset.range 60, s3cellB (s3X0 + i * s3DX) (s3X0 + (i + 1) * s3DX)
    (s3Y0 + j * s3DY) (s3Y0 + (j + 1) * s3DY) * s3DY

def s3Total : ℚ := ∑ i ∈ Finset.range 35, s3Strip i * s3DX

theorem s3Total_check : (38357 : ℚ) / 10 ^ 7 ≤ 4 * s3Total := by decide +kernel

theorem s3_inner_integrable {x a b : ℝ} (hx : α3 ≤ x) (ha : hRoot ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (s3K x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hm : Measurable (s3K x) := by
    have := measurable_s3K.comp (measurable_const.prodMk measurable_id : Measurable fun u : ℝ => (x, u))
    exact this
  refine Measure.integrableOn_of_bounded (M := profC / (hRoot * (α3 * hRoot)))
    measure_Icc_lt_top.ne hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => ?_)
  rw [Real.norm_eq_abs]
  exact s3K_abs_le (by norm_num [α3]) (by norm_num [hRoot]) hx (ha.trans hu.1)

theorem s3_strip_bound {i : ℕ} (hi : i < 35) {x : ℝ}
    (hx : x ∈ Icc ((s3X0 + i * s3DX : ℚ) : ℝ) ((s3X0 + (i + 1) * s3DX : ℚ) : ℝ)) :
    (s3Strip i : ℝ) ≤ ∫ u in hRoot..α3, s3K x u := by
  have hiR : (i : ℝ) + 1 ≤ 35 := by exact_mod_cast hi
  have hx0 : (9 / 100 : ℚ) ≤ s3X0 + i * s3DX := by
    unfold s3X0 s3DX; have : (0:ℚ) ≤ i := by positivity
    nlinarith
  have hx1 : s3X0 + (i + 1) * s3DX ≤ 25 / 128 := by
    unfold s3X0 s3DX; have : ((i : ℚ) + 1) ≤ 35 := by exact_mod_cast hi
    nlinarith
  have hxα : α3 ≤ x := by
    have h := (Rat.cast_le (K := ℝ)).2 hx0; push_cast at h
    have h' := hx.1; push_cast at h'
    unfold α3; linarith
  have e60 : ((s3Y0 : ℚ) : ℝ) + (60 : ℕ) * (s3DY : ℝ) = α3 := by
    unfold s3Y0 s3DY α3; push_cast; norm_num
  have hY : hRoot ≤ (s3Y0 : ℝ) := by unfold s3Y0 hRoot; norm_num
  have hδ : (0 : ℝ) ≤ s3DY := by unfold s3DY; norm_num
  have hg := grid_lower (f := s3K x) (a := (s3Y0 : ℝ)) hδ
    (fun j => (s3cellB (s3X0 + i * s3DX) (s3X0 + (i + 1) * s3DX)
      (s3Y0 + j * s3DY) (s3Y0 + (j + 1) * s3DY) : ℝ)) 60
    (s3_inner_integrable hxα hY (by rw [e60]; unfold s3Y0 α3; norm_num))
    (fun j _ u hu => s3cell_sound hx0 hx1 (by unfold s3Y0 s3DY; positivity) hx
      ⟨by push_cast; exact hu.1, by push_cast; exact hu.2⟩)
  rw [e60] at hg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (s3_inner_integrable (a := hRoot) (b := (s3Y0 : ℝ)) hxα le_rfl hY)
    (s3_inner_integrable (a := (s3Y0 : ℝ)) (b := α3) hxα hY (by unfold s3Y0 α3; norm_num))
  have hpos : 0 ≤ ∫ u in hRoot..(s3Y0 : ℝ), s3K x u :=
    intervalIntegral.integral_nonneg hY fun u hu =>
      s3K_nonneg (by unfold α3 at hxα; linarith) (by unfold hRoot at hu; linarith [hu.1])
  rw [← hsplit]
  unfold s3Strip
  push_cast
  linarith

theorem cert_s3_gain_proved : (38357 : ℝ) / 10 ^ 7 ≤ s3Gain := by
  rw [s3Gain_eq]
  have hδ : (0 : ℝ) ≤ s3DX := by unfold s3DX; norm_num
  have e35 : ((s3X0 : ℚ) : ℝ) + (35 : ℕ) * (s3DX : ℝ) = d03 := by
    unfold s3X0 s3DX d03; push_cast; norm_num
  have eX : ((s3X0 : ℚ) : ℝ) = α3 := by unfold s3X0 α3; norm_num
  have hg := grid_lower (f := fun x => ∫ u in hRoot..α3, s3K x u) (a := (s3X0 : ℝ)) hδ
    (fun i => (s3Strip i : ℝ)) 35 (by rw [e35, eX]; exact s3_outer_integrable)
    (fun i hi x hx => s3_strip_bound hi ⟨by push_cast; exact hx.1, by push_cast; exact hx.2⟩)
  rw [e35, eX] at hg
  have hc := (Rat.cast_le (K := ℝ)).2 s3Total_check
  unfold s3Total at hc
  push_cast at hc
  linarith

end Goldbach1745928.V7.Weight
