import Goldbach1745928.V7.Weight.BuchstabFubini
import Goldbach1745928.V7.Weight.CertProfile
import Goldbach1745928.SieveCalculus
import MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayMonotonicity
import MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayAsymptotic

/-!
# Profile helpers for the Buchstab certificates (eunha2)

Globally continuous versions `pU s = 𝓕(max s 1)`, `pL s = 𝒻(max s 1)`, bounds, monotonicity,
and the per-prefix formula (B): `𝓕(R/a)/a − 𝓕(R/b)/b = ∫_a^b 𝒻(R/u − 1)/u² du`.
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def pU (s : ℝ) : ℝ := profileUpper (max s 1)
noncomputable def pL (s : ℝ) : ℝ := profileLower (max s 1)

theorem pU_eq {s : ℝ} (hs : 1 ≤ s) : pU s = profileUpper s := by rw [pU, max_eq_left hs]
theorem pL_eq {s : ℝ} (hs : 1 ≤ s) : pL s = profileLower s := by rw [pL, max_eq_left hs]

theorem continuous_pU : Continuous pU :=
  cert_continuousOn_profileUpper.comp_continuous (by fun_prop) fun x => by
    simp only [mem_Ioi]; exact lt_of_lt_of_le one_pos (le_max_right _ _)

theorem continuous_pL : Continuous pL :=
  cert_continuousOn_profileLower.comp_continuous (by fun_prop) fun x => by
    simp only [mem_Ioi]; exact lt_of_lt_of_le one_pos (le_max_right _ _)

/-- A uniform bound for both profiles. -/
noncomputable def profC : ℝ := jr1965DelayConstant / (2 * Real.exp Real.eulerMascheroniConstant) + 1

theorem pU_bounds (s : ℝ) : 0 ≤ pU s ∧ pU s ≤ profC := by
  have h1 : (1 : ℝ) ≤ max s 1 := le_max_right _ _
  unfold pU profileUpper profC
  refine ⟨div_nonneg (jr1965F_pos (by linarith)).le cert_E_pos.le, ?_⟩
  have := div_le_div_of_nonneg_right (jr1965F_le_delayConstant h1) cert_E_pos.le
  linarith

theorem pL_bounds (s : ℝ) : 0 ≤ pL s ∧ pL s ≤ profC := by
  have h1 : (1 : ℝ) ≤ max s 1 := le_max_right _ _
  unfold pL profileLower profC
  refine ⟨div_nonneg (jr1965f_nonneg (by linarith)) cert_E_pos.le, ?_⟩
  have e1 : jr1965f (max s 1) ≤ jr1965F (max s 1) :=
    (jr1965f_le_one h1).trans (one_le_jr1965F h1)
  have := div_le_div_of_nonneg_right (e1.trans (jr1965F_le_delayConstant h1)) cert_E_pos.le
  linarith

theorem pU_anti {x y : ℝ} (hxy : x ≤ y) : pU y ≤ pU x := by
  unfold pU profileUpper
  apply div_le_div_of_nonneg_right _ cert_E_pos.le
  exact antitoneOn_jr1965F (mem_Ioi.mpr (lt_of_lt_of_le one_pos (le_max_right _ _)))
    (mem_Ioi.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))) (max_le_max hxy le_rfl)

theorem pL_mono {x y : ℝ} (hxy : x ≤ y) : pL x ≤ pL y := by
  unfold pL profileLower
  apply div_le_div_of_nonneg_right _ cert_E_pos.le
  exact monotoneOn_jr1965f (mem_Ioi.mpr (lt_of_lt_of_le one_pos (le_max_right _ _)))
    (mem_Ioi.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))) (max_le_max hxy le_rfl)

/-- Formula (B), upper profile: `(s𝓕)' = 𝒻(s−1)` for `s > 2`. -/
theorem upperB {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h2 : 2 < R / b) :
    pU (R / a) / a - pU (R / b) / b = ∫ u in a..b, pL (R / u - 1) / u ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hR : 0 < R := by
    have := (lt_div_iff₀ hb).mp h2; linarith
  have hge : ∀ u ∈ uIcc a b, 2 < R / u := fun u hu => by
    rw [uIcc_of_le hab] at hu
    exact h2.trans_le (div_le_div_of_nonneg_left hR.le (lt_of_lt_of_le ha hu.1) hu.2)
  have hpos : ∀ u ∈ uIcc a b, u ≠ 0 := fun u hu => by
    rw [uIcc_of_le hab] at hu; exact (lt_of_lt_of_le ha hu.1).ne'
  have e1 : ∀ u ∈ uIcc a b, pU (R / u) = profileUpper (R / u) := fun u hu =>
    pU_eq (by linarith [hge u hu])
  have hmem : ∀ x ∈ uIcc a b, x ∈ uIcc a b := fun x hx => hx
  rw [e1 a left_mem_uIcc, e1 b right_mem_uIcc]
  rw [Goldbach1745928.SieveCalculus.scaled_profile_integral profileUpper profileLower hR.ne' hpos (fun u hu => ?_) ?_]
  · apply intervalIntegral.integral_congr
    intro u hu
    simp only
    rw [pL_eq (by linarith [hge u hu])]
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 := hpos u hu
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.div ?_ (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)
    apply (cert_continuousOn_profileLower.continuousAt (Ioi_mem_nhds (by linarith [hge u hu]))).comp
    exact ((continuousAt_const.div continuousAt_id hu0).sub continuousAt_const)

  · exact cert_hasDerivAt_certH (hge u hu)

end Goldbach1745928.V7.Weight
