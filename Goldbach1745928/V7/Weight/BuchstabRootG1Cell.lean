import Goldbach1745928.V7.Weight.BuchstabRootG1F
import Goldbach1745928.V7.Weight.BuchstabRootDefs

/-!
# Cell bounds for the root gain `g₁` (eunha2)

On `[t₀,t₁]`, with `u = 1/t`: `s_old = T₀u - 1`, `s_new ≥ αu + β - 1` (`level1 ≥ α + βt`), and the
affine bounds of `𝓕` (`BuchstabRootG1F`) give `rootK1 t ≥ (P₀ + P₁u)u²`, integrated exactly.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

/-! ## `level1` on `[0, 25/128]` -/

theorem g1_level1_ge_half {t : ℝ} (_h0 : 0 ≤ t) (h1 : t ≤ 25 / 128) : (1 + t) / 2 ≤ level1 t := by
  have hv : capV1 t = (1 + t) / 2 := by
    unfold capV1
    have hA : (1 + t) / 2 ≤ (32 - 34 * t) / 39 := by linarith
    rw [min_eq_left hA, min_eq_left (by linarith)]
  exact hv ▸ le_max_left _ _

theorem g1_level1_ge_w {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 25 / 224) :
    153 / 256 - 3 * t / 8 ≤ level1 t := by
  have hw : capW t t t = 153 / 256 - 3 * t / 8 := by
    unfold capW psi
    have hA : 153 / 256 - 3 * t / 8 ≤ (66 - 34 * t) / 107 := by linarith
    rw [min_eq_right hA, min_eq_left (by linarith), if_pos (by linarith)]
  exact hw ▸ le_max_right _ _

/-! ## The integrand -/

theorem g1_measurable_level1 : Measurable level1 :=
  continuous_capV1.measurable.max (measurable_capW measurable_id measurable_id measurable_id)

theorem g1_measurable_rootK1 : Measurable rootK1 := by
  have hp := continuous_pU.measurable
  unfold rootK1
  exact ((hp.comp ((measurable_const.sub measurable_id).div measurable_id)).sub
    (hp.comp ((g1_measurable_level1.sub measurable_id).div measurable_id))).div
    (measurable_id.pow_const 2)

theorem g1_rootK1_nonneg {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 25 / 128) : 0 ≤ rootK1 t := by
  unfold rootK1
  apply div_nonneg _ (by positivity)
  have hl := g1_level1_ge_half h0.le h1
  have : (rootT0 - t) / t ≤ (level1 t - t) / t :=
    div_le_div_of_nonneg_right (by unfold rootT0; linarith) h0.le
  linarith [pU_anti this]

theorem g1_rootK1_abs {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) : |rootK1 t| ≤ 2 * profC / a ^ 2 := by
  have h1 := pU_bounds ((rootT0 - t) / t)
  have h2 := pU_bounds ((level1 t - t) / t)
  have ht0 : 0 < t := lt_of_lt_of_le ha ht
  unfold rootK1
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < t ^ 2)]
  calc _ ≤ 2 * profC / t ^ 2 := div_le_div_of_nonneg_right (abs_sub_le_iff.2
        ⟨by linarith, by linarith⟩) (by positivity)
    _ ≤ 2 * profC / a ^ 2 := by
        apply div_le_div_of_nonneg_left (by linarith) (by positivity)
        exact pow_le_pow_left₀ ha.le ht 2

theorem g1_rootK1_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable rootK1 volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := 2 * profC / a ^ 2)
    measure_Icc_lt_top.ne g1_measurable_rootK1.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
  rw [Real.norm_eq_abs]
  exact g1_rootK1_abs ha ht.1

/-! ## Grid lemma with integral cell bounds -/

theorem g1_grid {f : ℝ → ℝ} {a δ : ℝ} (hδ : 0 ≤ δ) (c : ℕ → ℝ) : ∀ n : ℕ,
    IntervalIntegrable f volume a (a + n * δ) →
    (∀ j < n, c j ≤ ∫ x in (a + j * δ)..(a + (j + 1) * δ), f x) →
    ∑ j ∈ Finset.range n, c j ≤ ∫ x in a..(a + n * δ), f x
  | 0, _, _ => by simp
  | n + 1, hf, hc => by
    have hsub : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ a + (n + 1 : ℕ) * δ →
        IntervalIntegrable f volume p q := fun p q hp hpq hq =>
      hf.mono_set (by
        rw [uIcc_of_le hpq, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hp hq)
    have hn : (0 : ℝ) ≤ n * δ := by positivity
    have e : a + ((n + 1 : ℕ) : ℝ) * δ = a + n * δ + δ := by push_cast; ring
    have ih := g1_grid hδ c n (hsub _ _ le_rfl (by linarith) (by rw [e]; linarith))
      (fun j hj => hc j (by omega))
    have h1 := hsub (a + n * δ) (a + (n + 1 : ℕ) * δ) (by linarith) (by rw [e]; linarith) le_rfl
    have hlast := hc n (by omega)
    have e2 : a + ((n : ℝ) + 1) * δ = a + ((n + 1 : ℕ) : ℝ) * δ := by push_cast; ring
    rw [e2] at hlast
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (hsub _ _ le_rfl (by linarith) (by rw [e]; linarith)) h1]
    linarith

/-! ## Rational cell data -/

def g1Al (t1 : ℚ) : ℚ := if t1 ≤ 25 / 224 then 153 / 256 else 1 / 2
def g1Be (t1 : ℚ) : ℚ := if t1 ≤ 25 / 224 then -3 / 8 else 1 / 2
def g1p (t1 : ℚ) : ℚ := 49 / 100 / t1 - 1
def g1q (t0 : ℚ) : ℚ := 49 / 100 / t0 - 1
def g1pp (t1 : ℚ) : ℚ := g1Al t1 / t1 + g1Be t1 - 1
def g1qq (t0 t1 : ℚ) : ℚ := g1Al t1 / t0 + g1Be t1 - 1
def g1r (t1 : ℚ) : ℚ := min (g1pp t1) 7

def g1A0 (t0 t1 : ℚ) : ℚ := g1FL0 (g1p t1) (g1q t0) - g1FL1 (g1p t1) (g1q t0)
def g1A1 (t0 t1 : ℚ) : ℚ := g1FL1 (g1p t1) (g1q t0) * (49 / 100)
def g1B0 (t0 t1 : ℚ) : ℚ :=
  if g1qq t0 t1 ≤ 7 then
    g1FU0 (g1pp t1) (g1qq t0 t1) + g1FU1 (g1pp t1) (g1qq t0 t1) * (g1Be t1 - 1)
  else g1FU0 (g1r t1) (g1r t1) + g1FU1 (g1r t1) (g1r t1) * g1r t1
def g1B1 (t0 t1 : ℚ) : ℚ :=
  if g1qq t0 t1 ≤ 7 then g1FU1 (g1pp t1) (g1qq t0 t1) * g1Al t1 else 0

def g1ok (t0 t1 : ℚ) : Prop :=
  0 < t0 ∧ 2 ≤ g1p t1 ∧ 2 ≤ g1pp t1 ∧
    (if g1qq t0 t1 ≤ 7 then g1HUok (g1pp t1) (g1qq t0 t1) else g1HUok (g1r t1) (g1r t1))

instance (t0 t1 : ℚ) : Decidable (g1ok t0 t1) := by unfold g1ok; infer_instance

def g1raw (t0 t1 : ℚ) : ℚ :=
  (g1A0 t0 t1 - g1B0 t0 t1) * (1 / t0 - 1 / t1) +
    (g1A1 t0 t1 - g1B1 t0 t1) * (1 / t0 ^ 2 - 1 / t1 ^ 2) / 2

def g1Cell (t0 t1 : ℚ) : ℚ :=
  if g1ok t0 t1 then max 0 ((⌊g1raw t0 t1 * 10 ^ 15⌋ : ℚ) / 10 ^ 15) else 0

/-! ## Soundness -/

theorem g1_poly_integral {P0 P1 a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (P0 + P1 * (1 / t)) * (1 / t) ^ 2 =
      P0 * (1 / a - 1 / b) + P1 * (1 / a ^ 2 - 1 / b ^ 2) / 2 := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => -P0 * t⁻¹ - P1 / 2 * t⁻¹ ^ 2)
      ((P0 + P1 * (1 / x)) * (1 / x) ^ 2) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
    have h3 : HasDerivAt (fun t : ℝ => -P0 * t⁻¹ - P1 / 2 * t⁻¹ ^ 2)
        (-P0 * -(x ^ 2)⁻¹ - P1 / 2 * (2 * x⁻¹ ^ 1 * -(x ^ 2)⁻¹)) x :=
      (h1.const_mul (-P0)).sub ((h1.pow 2).const_mul (P1 / 2))
    refine h3.congr_deriv ?_
    field_simp; ring
  have hb : b ≠ 0 := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · field_simp; ring
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hx0)

theorem g1_pointwise {t0 t1 : ℚ} (hok : g1ok t0 t1) (h25 : (t1 : ℝ) ≤ 25 / 128) {t : ℝ}
    (ht : t ∈ Icc (t0 : ℝ) t1) :
    ((g1A0 t0 t1 - g1B0 t0 t1 : ℚ) + (g1A1 t0 t1 - g1B1 t0 t1 : ℚ) * (1 / t)) * (1 / t) ^ 2 ≤
      rootK1 t := by
  obtain ⟨h0, hp2, hpp2, hU⟩ := hok
  obtain ⟨ht0, ht1⟩ := ht
  have h0R : (0 : ℝ) < t0 := by exact_mod_cast h0
  have htp : 0 < t := by linarith
  have h1R : (0 : ℝ) < t1 := by linarith
  have hp2R : (2 : ℝ) ≤ g1p t1 := by exact_mod_cast hp2
  have hpp2R : (2 : ℝ) ≤ g1pp t1 := by exact_mod_cast hpp2
  set u := 1 / t with hu
  have hu1 : (1 : ℝ) / t1 ≤ u := one_div_le_one_div_of_le htp ht1
  have hu0 : u ≤ (1 : ℝ) / t0 := one_div_le_one_div_of_le h0R ht0
  -- old argument
  have hso : (rootT0 - t) / t = 49 / 100 * u - 1 := by
    rw [hu]; unfold rootT0; field_simp
  have hpo : ((g1p t1 : ℚ) : ℝ) ≤ 49 / 100 * u - 1 := by
    unfold g1p; push_cast
    have := mul_le_mul_of_nonneg_left hu1 (by norm_num : (0:ℝ) ≤ 49 / 100)
    rw [div_eq_mul_one_div (49 / 100 : ℝ) (t1 : ℝ)]; linarith
  have hqo : 49 / 100 * u - 1 ≤ ((g1q t0 : ℚ) : ℝ) := by
    unfold g1q; push_cast
    have := mul_le_mul_of_nonneg_left hu0 (by norm_num : (0:ℝ) ≤ 49 / 100)
    rw [div_eq_mul_one_div (49 / 100 : ℝ) (t0 : ℝ)]; linarith
  have hA := g1FL_sound hp2R hpo hqo
  -- new argument
  have hlev : ((g1Al t1 : ℚ) : ℝ) + (g1Be t1 : ℚ) * t ≤ level1 t := by
    unfold g1Al g1Be
    by_cases hk : t1 ≤ 25 / 224
    · rw [if_pos hk, if_pos hk]
      have hkR : (t1 : ℝ) ≤ 25 / 224 := by
        have := (Rat.cast_le (K := ℝ)).2 hk; push_cast at this; exact this
      have := g1_level1_ge_w htp.le (by linarith)
      push_cast; linarith
    · rw [if_neg hk, if_neg hk]
      have := g1_level1_ge_half htp.le (by linarith)
      push_cast; linarith
  set σ : ℝ := (g1Al t1 : ℝ) * u + g1Be t1 - 1 with hσ
  have hsn : σ ≤ (level1 t - t) / t := by
    rw [hσ, hu, le_div_iff₀ htp]
    have : (g1Al t1 : ℝ) * (1 / t) * t = g1Al t1 := by field_simp
    nlinarith
  have hAl0 : (0 : ℝ) ≤ g1Al t1 := by unfold g1Al; split_ifs <;> norm_num
  have hpn : ((g1pp t1 : ℚ) : ℝ) ≤ σ := by
    unfold g1pp; push_cast
    have := mul_le_mul_of_nonneg_left hu1 hAl0
    rw [hσ, div_eq_mul_one_div ((g1Al t1 : ℚ) : ℝ) (t1 : ℝ)]; linarith
  have hqn : σ ≤ ((g1qq t0 t1 : ℚ) : ℝ) := by
    unfold g1qq; push_cast
    have := mul_le_mul_of_nonneg_left hu0 hAl0
    rw [hσ, div_eq_mul_one_div ((g1Al t1 : ℚ) : ℝ) (t0 : ℝ)]; linarith
  have hB : pU ((level1 t - t) / t) ≤ ((g1B0 t0 t1 : ℚ) : ℝ) + (g1B1 t0 t1 : ℚ) * u := by
    refine (pU_anti hsn).trans ?_
    unfold g1B0 g1B1
    by_cases hq7 : g1qq t0 t1 ≤ 7
    · rw [if_pos hq7] at hU
      rw [if_pos hq7, if_pos hq7]
      have := g1FU_sound hpp2R hpn hqn hU
      push_cast
      rw [hσ] at this; linarith
    · rw [if_neg hq7] at hU
      rw [if_neg hq7, if_neg hq7]
      have hr2 : (2 : ℝ) ≤ g1r t1 := by
        unfold g1r; push_cast; exact le_min hpp2R (by norm_num)
      have hrs : ((g1r t1 : ℚ) : ℝ) ≤ σ := by
        unfold g1r; push_cast; exact (min_le_left _ _).trans hpn
      have := g1FU_sound hr2 le_rfl le_rfl hU
      push_cast
      linarith [pU_anti hrs]
  unfold rootK1
  rw [hso]
  have hA' : ((g1A0 t0 t1 : ℚ) : ℝ) + (g1A1 t0 t1 : ℚ) * u ≤ pU (49 / 100 * u - 1) := by
    unfold g1A0 g1A1; push_cast; linarith
  have hu2 : 1 / t ^ 2 = u ^ 2 := by rw [hu]; field_simp
  rw [div_eq_mul_one_div, hu2]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg u)
  linarith

theorem g1Cell_sound {t0 t1 : ℚ} (h0 : (hRoot : ℝ) ≤ t0) (h01 : t0 ≤ t1)
    (h25 : (t1 : ℝ) ≤ 25 / 128) :
    (g1Cell t0 t1 : ℝ) ≤ ∫ t in (t0 : ℝ)..t1, rootK1 t := by
  have h0R : (0 : ℝ) < t0 := lt_of_lt_of_le (by norm_num [hRoot]) h0
  have h01R : (t0 : ℝ) ≤ t1 := by exact_mod_cast h01
  have hnn : 0 ≤ ∫ t in (t0 : ℝ)..t1, rootK1 t :=
    intervalIntegral.integral_nonneg h01R fun t ht =>
      g1_rootK1_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  unfold g1Cell
  split_ifs with hok
  · push_cast
    refine max_le hnn ?_
    have hfl : ((⌊g1raw t0 t1 * 10 ^ 15⌋ : ℚ) / 10 ^ 15 : ℚ) ≤ g1raw t0 t1 := by
      rw [div_le_iff₀ (by norm_num)]; exact Int.floor_le _
    have hflR : (((⌊g1raw t0 t1 * 10 ^ 15⌋ : ℚ) / 10 ^ 15 : ℚ) : ℝ) ≤ (g1raw t0 t1 : ℝ) := by
      exact_mod_cast hfl
    push_cast at hflR
    refine hflR.trans ?_
    have hI := intervalIntegral.integral_mono_on h01R
      (by
        apply ContinuousOn.intervalIntegrable
        intro x hx
        rw [uIcc_of_le h01R] at hx
        have hx0 : x ≠ 0 := by linarith [hx.1]
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := exact hx0))
      (g1_rootK1_integrable h0R h01R) (fun t ht => g1_pointwise hok h25 ht)
    rw [g1_poly_integral h0R h01R] at hI
    unfold g1raw
    push_cast at hI ⊢
    linarith
  · push_cast; exact hnn

/-! ## Blocks -/

def g1Blk (a δ : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, g1Cell (a + j * δ) (a + (j + 1) * δ)

theorem g1Blk_sound {a δ : ℚ} {n : ℕ} (ha : (hRoot : ℝ) ≤ a) (hδ : 0 ≤ δ)
    (hz : ((a + n * δ : ℚ) : ℝ) ≤ 25 / 128) :
    (g1Blk a δ n : ℝ) ≤ ∫ t in (a : ℝ)..(a + n * δ), rootK1 t := by
  have hδR : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le (by norm_num [hRoot]) ha
  push_cast at hz
  unfold g1Blk
  push_cast
  refine g1_grid hδR _ n (g1_rootK1_integrable ha0 (by nlinarith)) fun j hj => ?_
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have := g1Cell_sound (t0 := a + j * δ) (t1 := a + (j + 1) * δ)
    (by push_cast; nlinarith) (by nlinarith)
    (by push_cast; nlinarith)
  push_cast at this
  exact this

end Goldbach1745928.V7.Weight
