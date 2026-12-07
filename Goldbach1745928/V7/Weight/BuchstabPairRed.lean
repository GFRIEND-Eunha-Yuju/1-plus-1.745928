import Goldbach1745928.V7.Weight.BuchstabPair
import Goldbach1745928.V7.Weight.BuchstabS3Red

/-!
# Exact reduction of the pair tree (formula (B) for `𝒻`; eunha2)

`pairTreeDensity a b c d δ = L(pairDomain, α, pairCap) + pairGain a b c d δ` with
`pairGain = U(pairD3, last, pairCap ∘ init) − U(pairD3, last, pairCap3)`.
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set

/-- Formula (B), lower profile: `(s𝒻)' = 𝓕(s−1)` for `s > 2`. -/
theorem lowerB {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h2 : 2 < R / b) :
    pL (R / a) / a - pL (R / b) / b = ∫ u in a..b, pU (R / u - 1) / u ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hR : 0 < R := by
    have := (lt_div_iff₀ hb).mp h2; linarith
  have hge : ∀ u ∈ uIcc a b, 2 < R / u := fun u hu => by
    rw [uIcc_of_le hab] at hu
    exact h2.trans_le (div_le_div_of_nonneg_left hR.le (lt_of_lt_of_le ha hu.1) hu.2)
  have hpos : ∀ u ∈ uIcc a b, u ≠ 0 := fun u hu => by
    rw [uIcc_of_le hab] at hu; exact (lt_of_lt_of_le ha hu.1).ne'
  have e1 : ∀ u ∈ uIcc a b, pL (R / u) = profileLower (R / u) := fun u hu =>
    pL_eq (by linarith [hge u hu])
  rw [e1 a left_mem_uIcc, e1 b right_mem_uIcc]
  rw [Goldbach1745928.SieveCalculus.scaled_profile_integral profileLower profileUpper hR.ne' hpos
    (fun u hu => ?_) ?_]
  · apply intervalIntegral.integral_congr
    intro u hu
    simp only
    rw [pU_eq (by linarith [hge u hu])]
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 := hpos u hu
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.div ?_ (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)
    apply (cert_continuousOn_profileUpper.continuousAt (Ioi_mem_nhds (by linarith [hge u hu]))).comp
    exact ((continuousAt_const.div continuousAt_id hu0).sub continuousAt_const)
  · have h := (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.hasDerivAt_mul_jr1965f (hge u hu)).div_const
      (2 * Real.exp Real.eulerMascheroniConstant)
    have he : (fun x => x * profileLower x) =
        fun x => x * MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f x /
          (2 * Real.exp Real.eulerMascheroniConstant) := by
      funext x; unfold profileLower; rw [mul_div_assoc]
    rw [he]; exact h

/-- The Buchstab gain of the pair tree. -/
noncomputable def pairGain (a b c d δ : ℝ) : ℝ :=
  upperDensity (pairD3 a b c d δ) lastCut (fun t => pairCap (Fin.init t)) -
    upperDensity (pairD3 a b c d δ) lastCut pairCap3

section
variable {a b c d δ : ℝ}

theorem snoc3_0 (s : Fin 2 → ℝ) (u : ℝ) : (Fin.snoc s u : Fin 3 → ℝ) 0 = s 0 := rfl
theorem snoc3_1 (s : Fin 2 → ℝ) (u : ℝ) : (Fin.snoc s u : Fin 3 → ℝ) 1 = s 1 := rfl
theorem snoc3_2 (s : Fin 2 → ℝ) (u : ℝ) : (Fin.snoc s u : Fin 3 → ℝ) 2 = u := by
  simp [Fin.snoc]

/-- Residual of the pair cap. -/
noncomputable def pairR (t : Fin 2 → ℝ) : ℝ := pairCap t - t 0 - t 1

theorem measurable_pairR : Measurable pairR :=
  (measurable_pairCap.sub (measurable_pi_apply 0)).sub (measurable_pi_apply 1)

theorem pairDomain_pos {t : Fin 2 → ℝ} (hc : α3 ≤ c) (ht : t ∈ pairDomain a b c d) :
    α3 ≤ t 1 ∧ α3 ≤ t 0 := by
  obtain ⟨-, -, h3, -, h5⟩ := ht
  exact ⟨by linarith, by linarith⟩

/-- Integrand of `L(·, cutoff const e, pairCap)` in `pL` form. -/
theorem pair_lower_integrand {e : ℝ} (he : 0 < e) {t : Fin 2 → ℝ}
    (hR : e ≤ pairR t) :
    profileLower (residual (constCut e) pairCap t) / (constCut e t * ∏ i, t i) =
      pL (pairR t / e) / (e * (t 0 * t 1)) := by
  have hs : (∑ i, t i) = t 0 + t 1 := by simp [Fin.sum_univ_succ]
  have hp : (∏ i, t i) = t 0 * t 1 := by simp [Fin.prod_univ_succ]
  unfold residual constCut
  rw [hs, hp, pL_eq]
  · unfold pairR; ring_nf
  · rw [le_div_iff₀ he]; linarith

theorem pair_integrableOn {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S)
    (hSD : S ⊆ pairDomain a b c d) (hc : α3 ≤ c) {e : ℝ} (he : 0 < e) :
    IntegrableOn (fun t : Fin 2 → ℝ => pL (pairR t / e) / (e * (t 0 * t 1))) S := by
  refine integrableOn_of_bdd hS ((pairDomain_regular a b c d).2.1.subset hSD)
    ((continuous_pL.measurable.comp (measurable_pairR.div_const _)).div
      (measurable_const.mul ((measurable_pi_apply 0).mul (measurable_pi_apply 1))))
    (C := profC / (e * (α3 * α3))) fun t ht => ?_
  obtain ⟨h1, h0⟩ := pairDomain_pos hc (hSD ht)
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  have hb := pL_bounds (pairR t / e)
  have hd : 0 < e * (t 0 * t 1) := by have := hα.trans_le h1; have := hα.trans_le h0; positivity
  rw [abs_div, abs_of_nonneg hb.1, abs_of_pos hd]
  calc _ ≤ profC / (e * (t 0 * t 1)) := div_le_div_of_nonneg_right hb.2 hd.le
    _ ≤ profC / (e * (α3 * α3)) := by
        apply div_le_div_of_nonneg_left (hb.1.trans hb.2) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul h0 h1 hα.le (by linarith)) he.le

theorem lowerDensity_pair_eq {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S)
    (_hSD : S ⊆ pairDomain a b c d) (_hc : α3 ≤ c) {e : ℝ} (he : 0 < e)
    (hR : ∀ t ∈ S, e ≤ pairR t) :
    lowerDensity S (constCut e) pairCap =
      4 * ∫ t in S, pL (pairR t / e) / (e * (t 0 * t 1)) := by
  unfold lowerDensity
  congr 1
  exact setIntegral_congr_fun hS fun t ht => pair_lower_integrand he (hR t ht)

end

section
variable {a b c d δ : ℝ}

theorem profileLower_abs_le (x : ℝ) : |profileLower x| ≤ profC := by
  rcases le_total 1 x with h | h
  · rw [← pL_eq h]; have := pL_bounds x; rw [abs_of_nonneg this.1]; exact this.2
  · rw [cert_profileLower_of_le_two (by linarith), abs_zero]
    exact (pL_bounds 0).1.trans (pL_bounds 0).2

theorem pair_lowerIntegrable {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S)
    (hSD : S ⊆ pairDomain a b c d) (hc : α3 ≤ c) {e : ℝ} (he : 0 < e) :
    IntegrableOn (fun t => profileLower (residual (constCut e) pairCap t) /
      (constCut e t * ∏ i, t i)) S := by
  have hm : Measurable fun t : Fin 2 → ℝ => residual (constCut e) pairCap t := by
    unfold residual constCut
    exact (measurable_pairCap.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).div
      measurable_const
  refine integrableOn_of_bdd hS ((pairDomain_regular a b c d).2.1.subset hSD)
    ((cert_continuous_profileLower.measurable.comp hm).div
      (measurable_const.mul (Finset.measurable_prod _ fun i _ => measurable_pi_apply i)))
    (C := profC / (e * (α3 * α3))) fun t ht => ?_
  obtain ⟨h1, h0⟩ := pairDomain_pos hc (hSD ht)
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  have hp : (∏ i, t i) = t 0 * t 1 := by simp [Fin.prod_univ_succ]
  simp only [constCut]
  rw [hp]
  have hb := profileLower_abs_le (residual (constCut e) pairCap t)
  have hd : 0 < e * (t 0 * t 1) := by have := hα.trans_le h1; have := hα.trans_le h0; positivity
  rw [abs_div, abs_of_pos hd]
  calc _ ≤ profC / (e * (t 0 * t 1)) := div_le_div_of_nonneg_right hb hd.le
    _ ≤ profC / (e * (α3 * α3)) := by
        apply div_le_div_of_nonneg_left ((abs_nonneg _).trans hb) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul h0 h1 hα.le (by linarith)) he.le

theorem pairD3_regular_bounded (a b c d δ : ℝ) : Bornology.IsBounded (pairD3 a b c d δ) := by
  refine (Metric.isBounded_Icc (fun _ : Fin 3 => min (min a c) 0)
    (fun _ => max (max b d) 1)).subset fun t ht => ?_
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, -, h7, h8⟩ := mem_pairD3.mp ht
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hα : α3 < 1 := by norm_num [α3]
  have m1 := min_le_left (min a c) 0
  have m2 := min_le_right (min a c) 0
  have m3 := min_le_left a c
  have m4 := min_le_right a c
  have M1 := le_max_left (max b d) 1
  have M2 := le_max_right (max b d) 1
  have M3 := le_max_left b d
  have M4 := le_max_right b d
  constructor <;> intro i <;> fin_cases i
  all_goals first
    | (show min (min a c) 0 ≤ t 0; linarith) | (show min (min a c) 0 ≤ t 1; linarith)
    | (show min (min a c) 0 ≤ t 2; linarith) | (show t 0 ≤ max (max b d) 1; linarith)
    | (show t 1 ≤ max (max b d) 1; linarith) | (show t 2 ≤ max (max b d) 1; linarith)

/-- Integrand of the third children at cap `pairCap ∘ init`. -/
noncomputable def pairG3 (s : Fin 2 → ℝ) (u : ℝ) : ℝ :=
  pU (pairR s / u - 1) / (u * (s 0 * s 1 * u))

theorem pairD3_mem' {t : Fin 3 → ℝ} (_hc : α3 ≤ c) (ht : t ∈ pairD3 a b c d δ) :
    Fin.init t ∈ pairDomain a b c d ∧ Fin.init t ∈ pairPos δ ∧ hRoot ≤ t 2 ∧ t 2 < α3 := by
  have h := ht
  simp only [pairD3, extendDomain, Set.mem_inter_iff, constCut, Set.mem_ofPred_eq] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem upperDensity_pairD3_init (hc : α3 ≤ c) (hδ : 0 ≤ δ) :
    upperDensity (pairD3 a b c d δ) lastCut (fun t => pairCap (Fin.init t)) =
      4 * ∫ s in pairDomain a b c d ∩ pairPos δ, ∫ u in Ico hRoot α3, pairG3 s u := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  have hD2 : MeasurableSet (pairDomain a b c d ∩ pairPos δ) :=
    (pairDomain_regular a b c d).1.inter (measurableSet_pairPos δ)
  have hmg : Measurable fun t : Fin 3 → ℝ => pairG3 (Fin.init t) (t 2) := by
    have m2 : Measurable fun t : Fin 3 → ℝ => t 2 := measurable_pi_apply 2
    have mi : Measurable fun t : Fin 3 → ℝ => Fin.init t :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    have mR := measurable_pairR.comp mi
    unfold pairG3
    exact (continuous_pU.measurable.comp ((mR.div m2).sub measurable_const)).div
      (m2.mul ((((measurable_pi_apply 0).comp mi).mul ((measurable_pi_apply 1).comp mi)).mul m2))
  have hint : IntegrableOn (fun t : Fin 3 → ℝ => pairG3 (Fin.init t) (t 2))
      (extendDomain (pairDomain a b c d ∩ pairPos δ) (constCut α3) hRoot) := by
    refine integrableOn_of_bdd (measurableSet_pairD3 a b c d δ)
      (Bornology.IsBounded.subset (pairD3_regular_bounded a b c d δ) subset_rfl) hmg
      (C := profC / (hRoot * (α3 * α3 * hRoot))) fun t ht => ?_
    obtain ⟨hD, -, h2, -⟩ := pairD3_mem' hc ht
    obtain ⟨h1, h0⟩ := pairDomain_pos hc hD
    have hb := pU_bounds (pairR (Fin.init t) / t 2 - 1)
    have e0 : Fin.init t 0 = t 0 := rfl
    have e1 : Fin.init t 1 = t 1 := rfl
    unfold pairG3; rw [e0, e1]; rw [e0] at h0; rw [e1] at h1
    have hd : 0 < t 2 * (t 0 * t 1 * t 2) := by
      have := hh.trans_le h2; have := hα.trans_le h1; have := hα.trans_le h0; positivity
    rw [abs_div, abs_of_nonneg hb.1, abs_of_pos hd]
    calc _ ≤ profC / (t 2 * (t 0 * t 1 * t 2)) := div_le_div_of_nonneg_right hb.2 hd.le
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (hb.1.trans hb.2) (by positivity)
        have p0 := hα.trans_le h0
        have p1 := hα.trans_le h1
        exact mul_le_mul h2 (mul_le_mul (mul_le_mul h0 h1 hα.le (by linarith)) h2 hh.le
          (by positivity)) (by positivity) (by linarith)
  unfold upperDensity
  congr 1
  rw [setIntegral_congr_fun (measurableSet_pairD3 a b c d δ)
    (g := fun t : Fin 3 → ℝ => pairG3 (Fin.init t) (t 2)) fun t ht => ?_]
  · have e : pairD3 a b c d δ = extendDomain (pairDomain a b c d ∩ pairPos δ) (constCut α3) hRoot :=
      rfl
    rw [e, setIntegral_extendDomain _ _ _ _ hint hD2 measurable_const]
    refine setIntegral_congr_fun hD2 fun s _ => ?_
    simp only [constCut, Fin.init_snoc, snoc3_2]
  · obtain ⟨hD, hP, h2, -⟩ := pairD3_mem' hc ht
    have hpos : 0 < t 2 := hh.trans_le h2
    have hs : (∑ i, t i) = t 0 + t 1 + t 2 := by simp [Fin.sum_univ_succ]; ring
    have hp : (∏ i, t i) = t 0 * t 1 * t 2 := by simp [Fin.prod_univ_succ]; ring
    have e2 : t (Fin.last 2) = t 2 := rfl
    have e0 : Fin.init t 0 = t 0 := rfl
    have e1 : Fin.init t 1 = t 1 := rfl
    have hRp : pairR (Fin.init t) = pairCap (Fin.init t) - t 0 - t 1 := by
      unfold pairR; rw [e0, e1]
    unfold residual lastCut pairG3
    beta_reduce
    rw [hs, hp, e2, hRp, e0, e1, pU_eq]
    · congr 1; field_simp; ring_nf
    · have hP' : t 0 + t 1 + 2 * α3 + δ < pairCap (Fin.init t) := by
        have := hP; simp only [pairPos, Set.mem_ofPred_eq, e0, e1] at this; exact this
      have hu : t 2 < α3 := (pairD3_mem' hc ht).2.2.2
      rw [le_sub_iff_add_le, le_div_iff₀ hpos]; linarith

end

section
variable {a b c d δ : ℝ}

theorem pair_inner {s : Fin 2 → ℝ} (hc : α3 ≤ c) (hδ : 0 ≤ δ)
    (hs : s ∈ pairDomain a b c d ∩ pairPos δ) :
    ∫ u in Ico hRoot α3, pairG3 s u =
      pL (pairR s / hRoot) / (hRoot * (s 0 * s 1)) - pL (pairR s / α3) / (α3 * (s 0 * s 1)) := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  have hle : hRoot ≤ α3 := by norm_num [hRoot, α3]
  obtain ⟨h1, h0⟩ := pairDomain_pos hc hs.1
  have hx : 0 < s 0 * s 1 := mul_pos (hα.trans_le h0) (hα.trans_le h1)
  have hP : s 0 + s 1 + 2 * α3 + δ < pairCap s := hs.2
  have h2 : 2 < pairR s / α3 := by
    rw [lt_div_iff₀ hα]; unfold pairR; linarith
  rw [setIntegral_congr_fun measurableSet_Ico
    (g := fun u => (1 / (s 0 * s 1)) * (pU (pairR s / u - 1) / u ^ 2)) fun u hu => ?_]
  · rw [integral_const_mul, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle, ← lowerB hh hle h2]
    field_simp
  · have hu0 : 0 < u := lt_of_lt_of_le hh hu.1
    unfold pairG3
    field_simp

theorem pairTreeDensity_eq (hc : α3 ≤ c) (hδ : 0 ≤ δ) :
    pairTreeDensity a b c d δ =
      lowerDensity (pairDomain a b c d) (constCut α3) pairCap + pairGain a b c d δ := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  have hDm := (pairDomain_regular a b c d).1
  have hP := measurableSet_pairPos δ
  have hDP : MeasurableSet (pairDomain a b c d ∩ pairPos δ) := hDm.inter hP
  have hsub : pairDomain a b c d ∩ pairPos δ ⊆ pairDomain a b c d := inter_subset_left
  have hR : ∀ e, e ≤ 2 * α3 → ∀ t ∈ pairDomain a b c d ∩ pairPos δ, e ≤ pairR t := by
    intro e he t ht
    have : t 0 + t 1 + 2 * α3 + δ < pairCap t := ht.2
    unfold pairR; linarith
  -- split the lower density at α
  have hsplit : lowerDensity (pairDomain a b c d) (constCut α3) pairCap =
      lowerDensity (pairDomain a b c d ∩ pairPos δ) (constCut α3) pairCap +
        lowerDensity (pairDomain a b c d \ pairPos δ) (constCut α3) pairCap := by
    unfold lowerDensity
    rw [← mul_add, integral_inter_add_sdiff hP (pair_lowerIntegrable hDm subset_rfl hc hα)]
  have hLh := lowerDensity_pair_eq hDP hsub hc hh (hR _ (by norm_num [hRoot, α3]))
  have hLα := lowerDensity_pair_eq hDP hsub hc hα (hR _ (by norm_num [α3]))
  have hU := upperDensity_pairD3_init (a := a) (b := b) (d := d) hc hδ
  rw [setIntegral_congr_fun hDP fun s hs => pair_inner hc hδ hs] at hU
  rw [integral_sub (pair_integrableOn hDP hsub hc hh) (pair_integrableOn hDP hsub hc hα)] at hU
  unfold pairTreeDensity pairGain
  rw [hsplit]
  linarith

end

end Goldbach1745928.V7.Weight
