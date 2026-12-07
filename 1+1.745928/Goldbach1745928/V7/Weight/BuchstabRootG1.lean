import Goldbach1745928.V7.Weight.BuchstabRootDefs
import Goldbach1745928.V7.Weight.BuchstabRootG1Cert

/-!
# Base and first-level gain of the root tree (eunha2)

* `rootBase`: `𝒻(49/9) ≥ 𝒻(5.44) ≥ tabFLo 344` (S1); `𝒻(98/31) = log(67/31)·31/98` (S2).
* `rootG1`: the integrand is nonnegative, so `∫_{[h,z)} ≥ ∫_{49/800}^{z}`, bounded by the
  kernel-checked cell sums of `BuchstabRootG1Cert`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

theorem rootBase_s1 : (124702 / 10000 : ℝ) ≤ rootBase (9 / 100) := by
  have hc : (124702 / 10000 : ℚ) ≤ 400 / 9 * tabFLo 344 := by decide +kernel
  have hcR : (124702 / 10000 : ℝ) ≤ 400 / 9 * (tabFLo 344 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hc; push_cast at this; exact this
  have hf := (tabF_sound (k := 344) (by norm_num)).1
  have hm : pL (2 + ((344 : ℕ) : ℝ) / 100) ≤ pL (rootT0 / (9 / 100)) :=
    pL_mono (by unfold rootT0; norm_num)
  rw [pL_eq (by norm_num)] at hm
  unfold rootBase
  rw [show 4 * pL (rootT0 / (9 / 100)) / (9 / 100 : ℝ) = 400 / 9 * pL (rootT0 / (9 / 100)) by ring]
  linarith

theorem rootBase_s2 : (6291472 / 1000000 : ℝ) ≤ rootBase (31 / 200) := by
  have hl : certLogLowOk (67 / 31) (3853527 / 5000000) = true := by decide +kernel
  have hlR := certLogLowOk_sound hl
  push_cast at hlR
  have e : rootT0 / (31 / 200) = 98 / 31 := by unfold rootT0; norm_num
  unfold rootBase
  rw [e, pL_eq (by norm_num), cert_profileLower_eq (by norm_num) (by norm_num)]
  rw [show (98 / 31 : ℝ) - 1 = 67 / 31 by norm_num]
  rw [show 4 * (Real.log (67 / 31) / (98 / 31)) / (31 / 200 : ℝ) = 400 / 49 * Real.log (67 / 31)
    by ring]
  linarith

/-- `∫_{[h,z)} rootK1 ≥ ∫_a^z rootK1` for `h ≤ a ≤ z ≤ 25/128`. -/
theorem g1_restrict {a z : ℝ} (ha : hRoot ≤ a) (haz : a ≤ z) (hz : z ≤ 25 / 128) :
    (∫ t in a..z, rootK1 t) ≤ ∫ t in Ico hRoot z, rootK1 t := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  rw [intervalIntegral.integral_of_le haz, integral_Ioc_eq_integral_Ioo]
  have hI : IntegrableOn rootK1 (Ico hRoot z) := by
    have := (g1_rootK1_integrable hh (ha.trans haz))
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (ha.trans haz)] at this
    exact this.mono_set Ico_subset_Icc_self
  refine setIntegral_mono_set hI ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ico fun t ht => ?_
    exact g1_rootK1_nonneg (lt_of_lt_of_le hh ht.1) (by linarith [ht.2])
  · exact (Ioo_subset_Ico_self.trans (Ico_subset_Ico_left ha)).eventuallyLE

theorem g1_blk_real {a δ : ℚ} {n : ℕ} {L : ℚ} {b : ℝ} (hL : L ≤ g1Blk a δ n)
    (ha : (hRoot : ℝ) ≤ a) (hδ : 0 ≤ δ) (hb : ((a + n * δ : ℚ) : ℝ) = b) (hb2 : b ≤ 25 / 128) :
    (L : ℝ) ≤ ∫ t in (a : ℝ)..b, rootK1 t := by
  have h := g1Blk_sound (n := n) ha hδ (hb ▸ hb2)
  have hb' : (a : ℝ) + n * δ = b := by rw [← hb]; push_cast; ring
  rw [hb'] at h
  exact (by exact_mod_cast hL : (L : ℝ) ≤ g1Blk a δ n).trans h

theorem rootG1_s1 : (561 / 100000 : ℝ) ≤ rootG1 (9 / 100) := by
  have h := g1_blk_real (b := 9 / 100) g1S1_blk (by norm_num [hRoot]) (by norm_num)
    (by norm_num) (by norm_num)
  have hr := g1_restrict (a := ((49 / 800 : ℚ) : ℝ)) (z := 9 / 100) (by norm_num [hRoot])
    (by norm_num) (by norm_num)
  unfold rootG1
  push_cast at h hr
  linarith

theorem rootG1_s2 : (6110 / 10000 : ℝ) ≤ rootG1 (31 / 200) := by
  have h0 := g1_blk_real (b := 2 / 25) g1S2_blk0 (by norm_num [hRoot]) (by norm_num)
    (by norm_num) (by norm_num)
  have h1 := g1_blk_real (b := 79 / 800) g1S2_blk1 (by norm_num [hRoot]) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := g1_blk_real (b := 47 / 400) g1S2_blk2 (by norm_num [hRoot]) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := g1_blk_real (b := 109 / 800) g1S2_blk3 (by norm_num [hRoot]) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := g1_blk_real (b := 31 / 200) g1S2_blk4 (by norm_num [hRoot]) (by norm_num)
    (by norm_num) (by norm_num)
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have ii : ∀ p q : ℝ, 49 / 800 ≤ p → p ≤ q → IntervalIntegrable rootK1 volume p q :=
    fun p q hp hpq => g1_rootK1_integrable (by linarith) hpq
  push_cast at h0 h1 h2 h3 h4
  have hsum : (∫ t in (49 / 800 : ℝ)..(31 / 200), rootK1 t) =
      (∫ t in (49 / 800 : ℝ)..(2 / 25), rootK1 t) + (∫ t in (2 / 25 : ℝ)..(79 / 800), rootK1 t) +
      (∫ t in (79 / 800 : ℝ)..(47 / 400), rootK1 t) +
      (∫ t in (47 / 400 : ℝ)..(109 / 800), rootK1 t) +
      (∫ t in (109 / 800 : ℝ)..(31 / 200), rootK1 t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ii _ _ (by norm_num) (by norm_num))
        (ii _ _ (by norm_num) (by norm_num)),
      intervalIntegral.integral_add_adjacent_intervals (ii _ _ (by norm_num) (by norm_num))
        (ii _ _ (by norm_num) (by norm_num)),
      intervalIntegral.integral_add_adjacent_intervals (ii _ _ (by norm_num) (by norm_num))
        (ii _ _ (by norm_num) (by norm_num)),
      intervalIntegral.integral_add_adjacent_intervals (ii _ _ (by norm_num) (by norm_num))
        (ii _ _ (by norm_num) (by norm_num))]
  have hr := g1_restrict (a := 49 / 800) (z := 31 / 200) (by norm_num [hRoot])
    (by norm_num) (by norm_num)
  unfold rootG1
  linarith

end Goldbach1745928.V7.Weight
