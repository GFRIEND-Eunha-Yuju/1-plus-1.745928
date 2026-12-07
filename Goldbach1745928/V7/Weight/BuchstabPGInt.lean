import Goldbach1745928.V7.Weight.BuchstabPGSound

/-!
# The pair gain as an iterated integral of `pgKf` (eunha2)

`pairGain a b c d δPair = 4 ∫_a^b ∫_c^d ∫_h^α pgKf a b c d x y u`, plus measurability and a
global bound for `pgKf` (used for all integrability side conditions of the cell sums).
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set
open scoped Classical

/-- `pgKf` on `Fin 3 → ℝ`. -/
noncomputable def pgKt (a b c d : ℝ) (t : Fin 3 → ℝ) : ℝ := pgKf a b c d (t 0) (t 1) (t 2)

theorem vec_init3 (t : Fin 3 → ℝ) : (![t 0, t 1] : Fin 2 → ℝ) = Fin.init t := by
  funext i; fin_cases i <;> rfl

theorem snoc_vec3 (t : Fin 3 → ℝ) :
    (Fin.snoc (![t 0, t 1] : Fin 2 → ℝ) (t 2) : Fin 3 → ℝ) = t := by
  rw [vec_init3]; exact Fin.snoc_init_self t

/-- The gain integrand of a cap `T` on `pairD3`. -/
noncomputable def pgE (T : (Fin 3 → ℝ) → ℝ) (t : Fin 3 → ℝ) : ℝ :=
  pU ((T t - t 0 - t 1 - t 2) / t 2) / (t 2 * (t 0 * t 1 * t 2))

theorem pgKt_eq (a b c d : ℝ) (t : Fin 3 → ℝ) : pgKt a b c d t =
    if t ∈ pairD3 a b c d δPair then
      pgE (fun t => pairCap (Fin.init t)) t - pgE pairCap3 t else 0 := by
  unfold pgKt pgKf pgE
  rw [snoc_vec3, vec_init3]
  have hiff : (Fin.init t ∈ pairDomain a b c d ∩ pairPos δPair ∧ hRoot ≤ t 2 ∧ t 2 < α3) ↔
      t ∈ pairD3 a b c d δPair := Iff.rfl
  by_cases h : t ∈ pairD3 a b c d δPair
  · rw [if_pos (hiff.2 h), if_pos h, ← sub_div]
    congr 2
    have hu : 0 < t 2 := lt_of_lt_of_le (by norm_num [hRoot]) (hiff.2 h).2.1
    unfold pairR
    rw [← vec_init3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    rw [vec_init3]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

theorem measurable_pgE {T : (Fin 3 → ℝ) → ℝ} (hT : Measurable T) : Measurable (pgE T) := by
  have m0 : Measurable fun t : Fin 3 → ℝ => t 0 := measurable_pi_apply 0
  have m1 : Measurable fun t : Fin 3 → ℝ => t 1 := measurable_pi_apply 1
  have m2 : Measurable fun t : Fin 3 → ℝ => t 2 := measurable_pi_apply 2
  unfold pgE
  exact (continuous_pU.measurable.comp ((((hT.sub m0).sub m1).sub m2).div m2)).div
    (m2.mul ((m0.mul m1).mul m2))

theorem measurable_pairCap_init : Measurable fun t : Fin 3 → ℝ => pairCap (Fin.init t) :=
  measurable_pairCap.comp (measurable_pi_lambda _ fun _i => measurable_pi_apply _)

theorem measurable_pgKt (a b c d : ℝ) : Measurable (pgKt a b c d) := by
  rw [show pgKt a b c d = _ from funext (pgKt_eq a b c d)]
  exact Measurable.ite (measurableSet_pairD3 a b c d δPair)
    ((measurable_pgE measurable_pairCap_init).sub (measurable_pgE pairCap3PW.meas))
    measurable_const

/-- Global bound constant. -/
noncomputable def pgKC (c : ℝ) : ℝ := profC / (hRoot * (c * c * hRoot))

theorem pgKf_abs_le {a b c d : ℝ} (hc : 0 < c) (x y u : ℝ) : |pgKf a b c d x y u| ≤ pgKC c := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hC : 0 ≤ pgKC c := by
    unfold pgKC; have := (pU_bounds 0).1.trans (pU_bounds 0).2; positivity
  unfold pgKf
  split_ifs with h
  · obtain ⟨⟨hD, -⟩, hu, -⟩ := h
    have hy : c ≤ y := hD.2.2.1
    have hyx : y < x := hD.2.2.2.2
    have hx : c ≤ x := by linarith
    have b1 := pU_bounds (pairR ![x, y] / u - 1)
    have b2 := pU_bounds ((pairCap3 (Fin.snoc ![x, y] u) - x - y - u) / u)
    have hden : hRoot * (c * c * hRoot) ≤ u * (x * y * u) :=
      mul_le_mul hu (mul_le_mul (mul_le_mul hx hy hc.le (by linarith)) hu hh.le
        (by nlinarith)) (by positivity) (by linarith)
    have hd0 : 0 < hRoot * (c * c * hRoot) := by positivity
    have hu0 : 0 < u := hh.trans_le hu
    have hx0 : 0 < x := hc.trans_le hx
    have hy0 : 0 < y := hc.trans_le hy
    rw [abs_div, abs_of_pos (hd0.trans_le hden)]
    calc _ ≤ profC / (u * (x * y * u)) :=
          div_le_div_of_nonneg_right (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
            (hd0.trans_le hden).le
      _ ≤ _ := div_le_div_of_nonneg_left (b1.1.trans b1.2) hd0 hden
  · simpa using hC

section
variable {a b c d : ℝ}

theorem pgE_integrableOn (hc : α3 ≤ c) {T : (Fin 3 → ℝ) → ℝ} (hT : Measurable T) :
    IntegrableOn (pgE T) (pairD3 a b c d δPair) := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  have hα : (0 : ℝ) < α3 := by norm_num [α3]
  refine integrableOn_of_bdd (measurableSet_pairD3 a b c d δPair)
    (pairD3_regular_bounded a b c d δPair) (measurable_pgE hT)
    (C := profC / (hRoot * (α3 * α3 * hRoot))) fun t ht => ?_
  obtain ⟨hD, -, h2, -⟩ := pairD3_mem' hc ht
  obtain ⟨h1, h0⟩ := pairDomain_pos hc hD
  have e0 : Fin.init t 0 = t 0 := rfl
  have e1 : Fin.init t 1 = t 1 := rfl
  rw [e0] at h0; rw [e1] at h1
  have hb := pU_bounds ((T t - t 0 - t 1 - t 2) / t 2)
  unfold pgE
  have p0 := hα.trans_le h0
  have p1 := hα.trans_le h1
  have p2 := hh.trans_le h2
  have hd : 0 < t 2 * (t 0 * t 1 * t 2) := by positivity
  rw [abs_div, abs_of_nonneg hb.1, abs_of_pos hd]
  calc _ ≤ profC / (t 2 * (t 0 * t 1 * t 2)) := div_le_div_of_nonneg_right hb.2 hd.le
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (hb.1.trans hb.2) (by positivity)
      exact mul_le_mul h2 (mul_le_mul (mul_le_mul h0 h1 hα.le (by linarith)) h2 hh.le
        (by positivity)) (by positivity) (by linarith)

theorem upper_pairD3_eq (hc : α3 ≤ c) {T : (Fin 3 → ℝ) → ℝ}
    (hTge : ∀ t ∈ pairD3 a b c d δPair, pairCap (Fin.init t) ≤ T t) :
    upperDensity (pairD3 a b c d δPair) lastCut T = 4 * ∫ t in pairD3 a b c d δPair, pgE T t := by
  unfold upperDensity
  congr 1
  refine setIntegral_congr_fun (measurableSet_pairD3 a b c d δPair) fun t ht => ?_
  obtain ⟨hD, hP, h2, hu⟩ := pairD3_mem' hc ht
  have hpos : 0 < t 2 := lt_of_lt_of_le (by norm_num [hRoot]) h2
  have hs : (∑ i, t i) = t 0 + t 1 + t 2 := by simp [Fin.sum_univ_succ]; ring
  have hp : (∏ i, t i) = t 0 * t 1 * t 2 := by simp [Fin.prod_univ_succ]; ring
  have e2 : t (Fin.last 2) = t 2 := rfl
  have hP' : t 0 + t 1 + 2 * α3 + δPair < pairCap (Fin.init t) := hP
  have hδ : (0 : ℝ) ≤ δPair := by unfold δPair; positivity
  have hT := hTge t ht
  unfold residual lastCut pgE
  rw [hs, hp, e2, ← pU_eq]
  · congr 2; ring
  · rw [le_div_iff₀ hpos]; linarith

theorem pairGain_eq_set (hc : α3 ≤ c) :
    pairGain a b c d δPair = 4 * ∫ t in pairD3 a b c d δPair, pgKt a b c d t := by
  unfold pairGain
  rw [upper_pairD3_eq hc (fun t _ => le_rfl),
    upper_pairD3_eq hc (fun t _ => by rw [pairCap3]; exact le_max_left _ _), ← mul_sub,
    ← integral_sub (pgE_integrableOn hc measurable_pairCap_init)
      (pgE_integrableOn hc pairCap3PW.meas)]
  congr 1
  refine setIntegral_congr_fun (measurableSet_pairD3 a b c d δPair) fun t ht => ?_
  rw [pgKt_eq, if_pos ht]

end

theorem meas_paramInt {X : Type*} [MeasurableSpace X] {F : X → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) (s : Set ℝ) : Measurable fun x => ∫ u in s, F x u :=
  (hF.stronglyMeasurable.integral_prod_right (ν := volume.restrict s)).measurable

theorem setInt_abs_le {f : ℝ → ℝ} {C : ℝ} (hC : ∀ u, |f u| ≤ C) {p q : ℝ} (hpq : p ≤ q) :
    |∫ u in Ico p q, f u| ≤ C * (q - p) := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ico p q) (f := f)
    measure_Ico_lt_top (fun u _ => by rw [Real.norm_eq_abs]; exact hC u)
  rw [Real.norm_eq_abs, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)] at h
  exact h

section
variable {a b c d : ℝ}

theorem pgKt_support (_hc : α3 ≤ c) : Function.support (pgKt a b c d) ⊆ pairD3 a b c d δPair := by
  intro t ht
  by_contra h
  exact ht (by rw [pgKt_eq, if_neg h])

theorem pgKt_integrable (hc : α3 ≤ c) : Integrable (pgKt a b c d) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num [α3]) hc
  refine (integrableOn_iff_integrable_of_support_subset (pgKt_support hc)).1 ?_
  exact integrableOn_of_bdd (measurableSet_pairD3 a b c d δPair)
    (pairD3_regular_bounded a b c d δPair) (measurable_pgKt a b c d) (C := pgKC c)
    fun t _ => pgKf_abs_le hc0 _ _ _

/-- Coordinates of `ℝ³` as `Fin 3 → ℝ`. -/
theorem measurable_vec3 : Measurable fun p : (Fin 2 → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin 3 → ℝ) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

theorem pairGain_eq_iter (hc : α3 ≤ c) (_ha : 0 ≤ a) (hab : a ≤ b) (hcd : c ≤ d) (_hb : b ≤ 1)
    (_hd : d ≤ 1) :
    pairGain a b c d δPair =
      4 * ∫ x in a..b, ∫ y in c..d, ∫ u in hRoot..α3, pgKf a b c d x y u := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num [α3]) hc
  have hh : hRoot ≤ α3 := by norm_num [hRoot, α3]
  rw [pairGain_eq_set hc]
  congr 1
  set B2 : Set (Fin 2 → ℝ) := extendDomain (singleDomain a b) (constCut d) c
  set B3 : Set (Fin 3 → ℝ) := extendDomain B2 (constCut α3) hRoot
  have hI := pgKt_integrable (a := a) (b := b) (d := d) hc
  have hsub : pairD3 a b c d δPair ⊆ B3 := by
    intro t ht
    obtain ⟨hD, -, h2, h3⟩ := pairD3_mem' hc ht
    obtain ⟨d1, d2, d3, d4, -⟩ := hD
    exact ⟨⟨⟨d1, d2⟩, d3, d4⟩, h2, h3⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      rw [pgKt_eq, if_neg ht]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B3) (fun t ht => by
      rw [pgKt_eq, if_neg (fun h => ht (hsub h))])]
  have hB2 : MeasurableSet B2 := by
    have : B2 = {t | a ≤ t 0 ∧ t 0 < b ∧ c ≤ t 1 ∧ t 1 < d} := by
      ext t; simp only [B2, extendDomain, singleDomain, constCut, mem_ofPred_eq]; exact and_assoc
    rw [this]
    have m0 : Measurable fun t : Fin 2 → ℝ => t 0 := measurable_pi_apply 0
    have m1 : Measurable fun t : Fin 2 → ℝ => t 1 := measurable_pi_apply 1
    exact (measurableSet_le measurable_const m0).inter ((measurableSet_lt m0 measurable_const).inter
      ((measurableSet_le measurable_const m1).inter (measurableSet_lt m1 measurable_const)))
  rw [setIntegral_extendDomain B2 (constCut α3) hRoot _ hI.integrableOn hB2 measurable_const]
  have e3 : ∀ (s : Fin 2 → ℝ) (u : ℝ), pgKt a b c d (Fin.snoc s u) = pgKf a b c d (s 0) (s 1) u :=
    fun s u => by simp only [pgKt, snoc3_0, snoc3_1, snoc3_2]
  simp only [e3, constCut]
  set g2 : (Fin 2 → ℝ) → ℝ := fun s => ∫ u in Ico hRoot α3, pgKf a b c d (s 0) (s 1) u
  have hm2 : Measurable g2 := by
    have : Measurable (Function.uncurry fun (s : Fin 2 → ℝ) (u : ℝ) => pgKf a b c d (s 0) (s 1) u) := by
      have h := (measurable_pgKt a b c d).comp measurable_vec3
      have hf : (pgKt a b c d ∘ fun p : (Fin 2 → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin 3 → ℝ)) =
          Function.uncurry fun (s : Fin 2 → ℝ) (u : ℝ) => pgKf a b c d (s 0) (s 1) u :=
        funext fun p => e3 p.1 p.2
      rwa [hf] at h
    exact meas_paramInt this _
  have hb2 : ∀ s, |g2 s| ≤ pgKC c * (α3 - hRoot) := fun s =>
    setInt_abs_le (fun u => pgKf_abs_le hc0 _ _ _) hh
  have hBd : Bornology.IsBounded B2 := by
    refine (Metric.isBounded_Icc (fun _ : Fin 2 => min a c) (fun _ => max b d)).subset ?_
    intro t ht
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ht
    have h1' : a ≤ t 0 := h1
    have h2' : t 0 < b := h2
    have h3' : c ≤ t 1 := h3
    have h4' : t 1 < d := h4
    constructor <;> intro i <;> fin_cases i
    · show min a c ≤ t 0; exact (min_le_left _ _).trans h1'
    · show min a c ≤ t 1; exact (min_le_right _ _).trans h3'
    · show t 0 ≤ max b d; exact h2'.le.trans (le_max_left _ _)
    · show t 1 ≤ max b d; exact h4'.le.trans (le_max_right _ _)
  have hI2 : IntegrableOn g2 B2 := integrableOn_of_bdd hB2 hBd hm2 (fun t _ => hb2 t)
  rw [setIntegral_extendDomain (singleDomain a b) (constCut d) c g2 hI2
    (measurableSet_singleDomain a b) measurable_const]
  simp only [g2, constCut, snoc2_zero, snoc2_one]
  have hD : singleDomain a b = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ico a b := by
    ext t; simp [singleDomain, MeasurableEquiv.funUnique]
  rw [hD]
  have key := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun x => ∫ y in Ico c d, ∫ u in Ico hRoot α3, pgKf a b c d x y u) (Ico a b)
  have hfun : ∀ s : Fin 1 → ℝ, (∫ y in Ico c d, ∫ u in Ico hRoot α3, pgKf a b c d (s 0) y u) =
      (fun x => ∫ y in Ico c d, ∫ u in Ico hRoot α3, pgKf a b c d x y u)
        (MeasurableEquiv.funUnique (Fin 1) ℝ s) := by
    intro s; simp [MeasurableEquiv.funUnique]
  simp_rw [hfun]
  erw [key]
  have ico : ∀ {p q : ℝ} (f : ℝ → ℝ), p ≤ q → ∫ x in Ico p q, f x = ∫ x in p..q, f x :=
    fun f hpq => by
      rw [intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo,
        integral_Ico_eq_integral_Ioo]
  rw [ico _ hab]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [ico _ hcd]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [ico _ hh]

end
end Goldbach1745928.V7.Weight
