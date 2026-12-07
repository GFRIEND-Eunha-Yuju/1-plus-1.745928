import Goldbach1745928.V7.Weight.BuchstabRootDefs
import Goldbach1745928.V7.Weight.BuchstabPairRed

/-!
# Helpers for the root reduction (eunha2)

Measurability of the caps in real variables, a uniform bound `rootKc` for all integrands,
and the conversion of the set integrals over `rootD1`, `rootD2`, `rootD3` into iterated real
integrals.
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set
open scoped Classical

section meas
variable {X : Type*} [MeasurableSpace X]

theorem meas_level1 {a : X → ℝ} (ha : Measurable a) : Measurable fun x => level1 (a x) :=
  (continuous_capV1.measurable.comp ha).max (measurable_capW ha ha ha)

theorem meas_level2 {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => level2 (a x) (b x) := by
  unfold level2
  exact ((meas_level1 ha).max (continuous_capV1.measurable.comp hb)).max
    ((continuous_capV1.measurable.comp (ha.add hb)).max (measurable_capW ha hb hb))

theorem meas_psiLt {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => psiLt (a x) (b x) := by
  unfold psiLt
  exact Measurable.ite (measurableSet_lt hb ha) ha measurable_const

theorem meas_level3 {a b c : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) : Measurable fun x => level3 (a x) (b x) (c x) := by
  unfold level3
  have v := fun {f : X → ℝ} (hf : Measurable f) => continuous_capV1.measurable.comp hf
  exact ((meas_level2 ha hb).max (v ((ha.add hb).add hc))).max
    (((measurable_capW ha hb hc).max (measurable_capW ha hc hb)).max
      ((meas_psiLt (v (ha.add hc)) (((ha.add (hb.const_mul 2)).add hc))).max
        (meas_psiLt (v (hb.add hc)) (((ha.const_mul 2).add hb).add hc))))

theorem measSet_rootPos2 {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {x | rootPos2 (a x) (b x)} :=
  measurableSet_lt (((ha.add (hb.const_mul 3)).add_const _)) (meas_level2 ha hb)

theorem meas_paramIco {F : X → ℝ → ℝ} (hF : Measurable fun p : X × ℝ => F p.1 p.2)
    {b : X → ℝ} (hb : Measurable b) (c : ℝ) : Measurable fun x => ∫ u in Ico c (b x), F x u := by
  have e : ∀ x, ∫ u in Ico c (b x), F x u =
      ∫ u in univ, (if c ≤ u ∧ u < b x then F x u else 0) := fun x => by
    rw [Measure.restrict_univ, ← integral_indicator measurableSet_Ico]
    congr 1; funext u; simp [indicator, mem_Ico]
  simp_rw [e]
  have hG : Measurable fun p : X × ℝ => if c ≤ p.2 ∧ p.2 < b p.1 then F p.1 p.2 else 0 :=
    Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hb.comp measurable_fst))) hF measurable_const
  exact (hG.stronglyMeasurable.integral_prod_right (ν := volume.restrict univ)).measurable

end meas

/-! ## Integrands of the four tree terms (real variables) -/

noncomputable def rrP (x : ℝ) : ℝ := pU ((rootT0 - x) / x) / x ^ 2
noncomputable def rrQ (x : ℝ) : ℝ := pU ((level1 x - x) / hRoot) / (hRoot * x)
noncomputable def rrB (x : ℝ) : ℝ := pU ((level1 x - x) / x) / x ^ 2
noncomputable def rrM (x y : ℝ) : ℝ := pL ((level1 x - x - y) / y) / (y * (x * y))
noncomputable def rrNh (x y : ℝ) : ℝ := pL ((level2 x y - x - y) / hRoot) / (hRoot * (x * y))
noncomputable def rrNy (x y : ℝ) : ℝ := pL ((level2 x y - x - y) / y) / (y * (x * y))
noncomputable def rrU2 (x y u : ℝ) : ℝ :=
  pU ((level2 x y - x - y - u) / u) / (u * (x * y * u))
noncomputable def rrU3 (x y u : ℝ) : ℝ :=
  pU ((level3 x y u - x - y - u) / u) / (u * (x * y * u))
noncomputable def rrA (x y : ℝ) : ℝ := if rootPos2 x y then rrNh x y else 0
noncomputable def rrC (x y : ℝ) : ℝ :=
  if rootPos2 x y then ∫ u in Ico hRoot y, rrU3 x y u else 0
noncomputable def rrE (x y : ℝ) : ℝ := ∫ u in Ico hRoot y, rootK3 x y u

/-- Uniform bound for all integrands on `{coordinates ≥ h}`. -/
noncomputable def rootKc : ℝ := 2 * profC / hRoot ^ 4

theorem profC_nonneg : 0 ≤ profC := (pU_bounds 0).1.trans (pU_bounds 0).2

theorem rootKc_nonneg : 0 ≤ rootKc := by
  unfold rootKc; have := profC_nonneg; positivity

theorem hRoot_pos : (0 : ℝ) < hRoot := by norm_num [hRoot]

theorem den4 {a b c d : ℝ} (ha : hRoot ≤ a) (hb : hRoot ≤ b) (hc : hRoot ≤ c) (hd : hRoot ≤ d) :
    hRoot ^ 4 ≤ a * b * c * d := by
  have h0 := hRoot_pos.le
  have hb0 := h0.trans hb
  have hc0 := h0.trans hc
  have ha0 := h0.trans ha
  calc hRoot ^ 4 = hRoot * hRoot * hRoot * hRoot := by ring
    _ ≤ a * b * c * d := mul_le_mul (mul_le_mul (mul_le_mul ha hb h0 (h0.trans ha)) hc h0
        (by positivity)) hd h0 (by have := h0.trans ha; positivity)

theorem abs_div_le_Kc {a D : ℝ} (ha : |a| ≤ 2 * profC) (hD : hRoot ^ 4 ≤ D) :
    |a / D| ≤ rootKc := by
  have hp : 0 < hRoot ^ 4 := by have := hRoot_pos; positivity
  rw [abs_div, abs_of_pos (hp.trans_le hD)]
  calc |a| / D ≤ 2 * profC / D := div_le_div_of_nonneg_right ha (hp.trans_le hD).le
    _ ≤ 2 * profC / hRoot ^ 4 :=
        div_le_div_of_nonneg_left (by have := profC_nonneg; positivity) hp hD

theorem abs_pU_le (s : ℝ) : |pU s| ≤ 2 * profC := by
  have := pU_bounds s; rw [abs_of_nonneg this.1]; linarith

theorem abs_pL_le (s : ℝ) : |pL s| ≤ 2 * profC := by
  have := pL_bounds s; rw [abs_of_nonneg this.1]; linarith

theorem abs_pU_sub_le (s t : ℝ) : |pU s - pU t| ≤ 2 * profC := by
  have := pU_bounds s; have := pU_bounds t
  rw [abs_le]; constructor <;> linarith

theorem abs_pL_sub_le (s t : ℝ) : |pL s - pL t| ≤ 2 * profC := by
  have := pL_bounds s; have := pL_bounds t
  rw [abs_le]; constructor <;> linarith

theorem one_ge_h : hRoot ≤ 1 := by norm_num [hRoot]

theorem intIco {f : ℝ → ℝ} (hf : Measurable f) {c d K : ℝ} (hb : ∀ y ∈ Ico c d, |f y| ≤ K) :
    IntegrableOn f (Ico c d) :=
  Measure.integrableOn_of_bounded (M := K) measure_Ico_lt_top.ne hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ico fun y hy => by
      rw [Real.norm_eq_abs]; exact hb y hy)

theorem absIco {f : ℝ → ℝ} {c d : ℝ} (hcd : d ≤ c + 1) (hb : ∀ y ∈ Ico c d, |f y| ≤ rootKc) :
    |∫ y in Ico c d, f y| ≤ rootKc := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ico c d) (f := f)
    measure_Ico_lt_top (fun u hu => by rw [Real.norm_eq_abs]; exact hb u hu)
  rw [Real.norm_eq_abs, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal'] at h
  refine h.trans ?_
  have := rootKc_nonneg
  calc rootKc * max (d - c) 0 ≤ rootKc * 1 :=
        mul_le_mul_of_nonneg_left (max_le (by linarith) zero_le_one) this
    _ = rootKc := mul_one _

section meas2
variable {X : Type*} [MeasurableSpace X] {a b c : X → ℝ}

theorem mpU {f : X → ℝ} (hf : Measurable f) : Measurable fun x => pU (f x) :=
  continuous_pU.measurable.comp hf
theorem mpL {f : X → ℝ} (hf : Measurable f) : Measurable fun x => pL (f x) :=
  continuous_pL.measurable.comp hf

theorem meas_rrP (ha : Measurable a) : Measurable fun x => rrP (a x) := by
  unfold rrP; exact (mpU ((measurable_const.sub ha).div ha)).div (ha.pow_const 2)
theorem meas_rrQ (ha : Measurable a) : Measurable fun x => rrQ (a x) := by
  unfold rrQ; exact (mpU (((meas_level1 ha).sub ha).div_const _)).div (ha.const_mul _)
theorem meas_rrB (ha : Measurable a) : Measurable fun x => rrB (a x) := by
  unfold rrB; exact (mpU (((meas_level1 ha).sub ha).div ha)).div (ha.pow_const 2)
theorem meas_rrM (ha : Measurable a) (hb : Measurable b) : Measurable fun x => rrM (a x) (b x) := by
  unfold rrM; exact (mpL ((((meas_level1 ha).sub ha).sub hb).div hb)).div (hb.mul (ha.mul hb))
theorem meas_rrNh (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => rrNh (a x) (b x) := by
  unfold rrNh
  exact (mpL ((((meas_level2 ha hb).sub ha).sub hb).div_const _)).div ((ha.mul hb).const_mul _)
theorem meas_rrNy (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => rrNy (a x) (b x) := by
  unfold rrNy
  exact (mpL ((((meas_level2 ha hb).sub ha).sub hb).div hb)).div (hb.mul (ha.mul hb))
theorem meas_rrU2 (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun x => rrU2 (a x) (b x) (c x) := by
  unfold rrU2
  exact (mpU (((((meas_level2 ha hb).sub ha).sub hb).sub hc).div hc)).div
    (hc.mul ((ha.mul hb).mul hc))
theorem meas_rrU3 (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun x => rrU3 (a x) (b x) (c x) := by
  unfold rrU3
  exact (mpU (((((meas_level3 ha hb hc).sub ha).sub hb).sub hc).div hc)).div
    (hc.mul ((ha.mul hb).mul hc))
theorem meas_rrA (ha : Measurable a) (hb : Measurable b) : Measurable fun x => rrA (a x) (b x) := by
  unfold rrA; exact Measurable.ite (measSet_rootPos2 ha hb) (meas_rrNh ha hb) measurable_const
theorem meas_rootK1 (ha : Measurable a) : Measurable fun x => rootK1 (a x) := by
  unfold rootK1
  exact ((mpU ((measurable_const.sub ha).div ha)).sub (mpU (((meas_level1 ha).sub ha).div ha))).div
    (ha.pow_const 2)
theorem meas_rootK2 (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => rootK2 (a x) (b x) := by
  unfold rootK2
  exact Measurable.ite (measSet_rootPos2 ha hb)
    (((mpL ((((meas_level2 ha hb).sub ha).sub hb).div hb)).sub
      (mpL ((((meas_level1 ha).sub ha).sub hb).div hb))).div (hb.mul (ha.mul hb))) measurable_const
theorem meas_rootKS (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => rootKS (a x) (b x) := by
  have e : (fun x => rootKS (a x) (b x)) =
      fun x => if rootPos2 (a x) (b x) then 0 else rrM (a x) (b x) := by
    funext x; rfl
  rw [e]; exact Measurable.ite (measSet_rootPos2 ha hb) measurable_const (meas_rrM ha hb)
theorem meas_rootK3 (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun x => rootK3 (a x) (b x) (c x) := by
  have e : (fun x => rootK3 (a x) (b x) (c x)) =
      fun x => if rootPos2 (a x) (b x) then rrU2 (a x) (b x) (c x) - rrU3 (a x) (b x) (c x)
        else 0 := by
    funext x; unfold rootK3 rrU2 rrU3; split_ifs <;> ring
  rw [e]
  exact Measurable.ite (measSet_rootPos2 ha hb) ((meas_rrU2 ha hb hc).sub (meas_rrU3 ha hb hc))
    measurable_const

end meas2

/-! ## Joint measurability of the parametric integrals -/

theorem meas_rrC : Measurable fun p : ℝ × ℝ => rrC p.1 p.2 := by
  unfold rrC
  refine Measurable.ite (measSet_rootPos2 measurable_fst measurable_snd) ?_ measurable_const
  exact meas_paramIco (F := fun p : ℝ × ℝ => fun u => rrU3 p.1 p.2 u)
    (meas_rrU3 (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      measurable_snd) measurable_snd hRoot

theorem meas_rrE : Measurable fun p : ℝ × ℝ => rrE p.1 p.2 := by
  unfold rrE
  exact meas_paramIco (F := fun p : ℝ × ℝ => fun u => rootK3 p.1 p.2 u)
    (meas_rootK3 (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      measurable_snd) measurable_snd hRoot

theorem meas_int2 {F : ℝ → ℝ → ℝ} (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) :
    Measurable fun x => ∫ y in Ico hRoot x, F x y :=
  meas_paramIco hF measurable_id hRoot

/-! ## Bounds -/

section bnd
variable {x y u : ℝ}

theorem bnd_rrP (hx : hRoot ≤ x) : |rrP x| ≤ rootKc :=
  abs_div_le_Kc (abs_pU_le _) (by
    have := den4 hx hx one_ge_h one_ge_h; nlinarith)
theorem bnd_rrQ (hx : hRoot ≤ x) : |rrQ x| ≤ rootKc :=
  abs_div_le_Kc (abs_pU_le _) (by
    have := den4 le_rfl hx one_ge_h one_ge_h; nlinarith)
theorem bnd_rrB (hx : hRoot ≤ x) : |rrB x| ≤ rootKc :=
  abs_div_le_Kc (abs_pU_le _) (by
    have := den4 hx hx one_ge_h one_ge_h; nlinarith)
theorem bnd_rootK1 (hx : hRoot ≤ x) : |rootK1 x| ≤ rootKc :=
  abs_div_le_Kc (abs_pU_sub_le _ _) (by
    have := den4 hx hx one_ge_h one_ge_h; nlinarith)

theorem den_xy (hx : hRoot ≤ x) (hy : hRoot ≤ y) : hRoot ^ 4 ≤ y * (x * y) := by
  have := den4 hy hx hy one_ge_h; nlinarith
theorem den_hxy (hx : hRoot ≤ x) (hy : hRoot ≤ y) : hRoot ^ 4 ≤ hRoot * (x * y) := by
  have := den4 le_rfl hx hy one_ge_h; nlinarith
theorem den_xyu (hx : hRoot ≤ x) (hy : hRoot ≤ y) (hu : hRoot ≤ u) :
    hRoot ^ 4 ≤ u * (x * y * u) := by
  have := den4 hu hx hy hu; nlinarith

theorem bnd_rrM (hx : hRoot ≤ x) (hy : hRoot ≤ y) : |rrM x y| ≤ rootKc :=
  abs_div_le_Kc (abs_pL_le _) (den_xy hx hy)
theorem bnd_rrNy (hx : hRoot ≤ x) (hy : hRoot ≤ y) : |rrNy x y| ≤ rootKc :=
  abs_div_le_Kc (abs_pL_le _) (den_xy hx hy)
theorem bnd_rrNh (hx : hRoot ≤ x) (hy : hRoot ≤ y) : |rrNh x y| ≤ rootKc :=
  abs_div_le_Kc (abs_pL_le _) (den_hxy hx hy)
theorem bnd_rrA (hx : hRoot ≤ x) (hy : hRoot ≤ y) : |rrA x y| ≤ rootKc := by
  unfold rrA; split_ifs
  · exact bnd_rrNh hx hy
  · simpa using rootKc_nonneg
theorem bnd_rootK2 (hx : hRoot ≤ x) (hy : hRoot ≤ y) : |rootK2 x y| ≤ rootKc := by
  unfold rootK2; split_ifs
  · exact abs_div_le_Kc (abs_pL_sub_le _ _) (den_xy hx hy)
  · simpa using rootKc_nonneg
theorem bnd_rootKS (hx : hRoot ≤ x) (hy : hRoot ≤ y) : |rootKS x y| ≤ rootKc := by
  unfold rootKS; split_ifs
  · simpa using rootKc_nonneg
  · exact abs_div_le_Kc (abs_pL_le _) (den_xy hx hy)
theorem bnd_rrU2 (hx : hRoot ≤ x) (hy : hRoot ≤ y) (hu : hRoot ≤ u) : |rrU2 x y u| ≤ rootKc :=
  abs_div_le_Kc (abs_pU_le _) (den_xyu hx hy hu)
theorem bnd_rrU3 (hx : hRoot ≤ x) (hy : hRoot ≤ y) (hu : hRoot ≤ u) : |rrU3 x y u| ≤ rootKc :=
  abs_div_le_Kc (abs_pU_le _) (den_xyu hx hy hu)
theorem bnd_rootK3 (hx : hRoot ≤ x) (hy : hRoot ≤ y) (hu : hRoot ≤ u) :
    |rootK3 x y u| ≤ rootKc := by
  unfold rootK3; split_ifs
  · exact abs_div_le_Kc (abs_pU_sub_le _ _) (den_xyu hx hy hu)
  · simpa using rootKc_nonneg
theorem bnd_rrC (hx : hRoot ≤ x) (hy : y ≤ hRoot + 1) : |rrC x y| ≤ rootKc := by
  unfold rrC; split_ifs with hp
  · exact absIco hy fun _u hu => bnd_rrU3 hx (hu.1.trans hu.2.le) hu.1
  · simpa using rootKc_nonneg
theorem bnd_rrE (hx : hRoot ≤ x) (hy : y ≤ hRoot + 1) : |rrE x y| ≤ rootKc :=
  absIco hy fun _u hu => bnd_rootK3 hx (hu.1.trans hu.2.le) hu.1

end bnd

/-! ## Set integrals over `rootD1`, `rootD2`, `rootD3` as iterated integrals -/

theorem int_rootD1 (z : ℝ) (f : ℝ → ℝ) :
    ∫ t in rootD1 hRoot z, f (t 0) = ∫ x in Ico hRoot z, f x := by
  have hD : rootD1 hRoot z = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ico hRoot z := by
    rw [rootD1_eq]; ext t; simp [singleDomain, MeasurableEquiv.funUnique]
  rw [hD]
  have key := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) f (Ico hRoot z)
  have hfun : ∀ s : Fin 1 → ℝ, f (s 0) = f (MeasurableEquiv.funUnique (Fin 1) ℝ s) := by
    intro s; simp [MeasurableEquiv.funUnique]
  simp_rw [hfun]
  erw [key]

theorem measurableSet_rootD2 (z : ℝ) : MeasurableSet (rootD2 hRoot z) := by
  have e : rootD2 hRoot z = {t | hRoot ≤ t 0 ∧ t 0 < z ∧ hRoot ≤ t 1 ∧ t 1 < t 0} := by
    ext t; exact mem_rootD2
  rw [e]
  have m0 : Measurable fun t : Fin 2 → ℝ => t 0 := measurable_pi_apply 0
  have m1 : Measurable fun t : Fin 2 → ℝ => t 1 := measurable_pi_apply 1
  exact (measurableSet_le measurable_const m0).inter ((measurableSet_lt m0 measurable_const).inter
    ((measurableSet_le measurable_const m1).inter (measurableSet_lt m1 m0)))

theorem measurableSet_pos2 : MeasurableSet (pos2 δRoot) :=
  measSet_rootPos2 (measurable_pi_apply 0) (measurable_pi_apply 1)

theorem bounded_rootD2 {z : ℝ} (hz : z ≤ 1) : Bornology.IsBounded (rootD2 hRoot z) := by
  refine (Metric.isBounded_Icc (0 : Fin 2 → ℝ) 1).subset fun t ht => ?_
  obtain ⟨a, b, c, d⟩ := mem_rootD2.mp ht
  have h0 := hRoot_pos.le
  constructor <;> intro i <;> fin_cases i
  all_goals first
    | (show (0 : ℝ) ≤ t 0; linarith) | (show (0 : ℝ) ≤ t 1; linarith)
    | (show t 0 ≤ 1; linarith) | (show t 1 ≤ 1; linarith)

theorem int_rootD2 (z : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (fun t : Fin 2 → ℝ => f (t 0) (t 1)) (rootD2 hRoot z)) :
    ∫ t in rootD2 hRoot z, f (t 0) (t 1) = ∫ x in Ico hRoot z, ∫ y in Ico hRoot x, f x y := by
  have hm : MeasurableSet (rootD1 hRoot z) := by
    rw [rootD1_eq]; exact measurableSet_singleDomain _ _
  rw [rootD2, setIntegral_extendDomain _ _ _ _ hf hm (measurable_pi_apply _)]
  simp only [snoc2_zero, snoc2_one, lastCut]
  exact int_rootD1 z (fun x => ∫ y in Ico hRoot x, f x y)

theorem int_rootD3 (z : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IntegrableOn (fun t : Fin 3 → ℝ => f (t 0) (t 1) (t 2)) (rootD3 hRoot z δRoot))
    (hg : IntegrableOn (fun t : Fin 2 → ℝ =>
      if rootPos2 (t 0) (t 1) then ∫ u in Ico hRoot (t 1), f (t 0) (t 1) u else 0)
      (rootD2 hRoot z)) :
    ∫ t in rootD3 hRoot z δRoot, f (t 0) (t 1) (t 2) = ∫ x in Ico hRoot z, ∫ y in Ico hRoot x,
      if rootPos2 x y then ∫ u in Ico hRoot y, f x y u else 0 := by
  rw [rootD3, setIntegral_extendDomain _ _ _ _ hf
    ((measurableSet_rootD2 z).inter measurableSet_pos2) (measurable_pi_apply _)]
  simp only [snoc3_0, snoc3_1, snoc3_2]
  rw [← int_rootD2 z hg, ← setIntegral_indicator measurableSet_pos2]
  refine setIntegral_congr_fun (measurableSet_rootD2 z) fun t _ => ?_
  simp only [indicator_apply]
  rfl

/-! ## The four tree terms as iterated integrals -/

theorem rootL0_eq : lowerDensity rootDomain (constCut hRoot) (constCut (49 / 100)) =
    4 * (pL (rootT0 / hRoot) / hRoot) := by
  unfold lowerDensity rootDomain
  rw [Measure.restrict_univ,
    show (volume : Measure (Fin 0 → ℝ)) = Measure.dirac isEmptyElim from Measure.pi_of_empty _ _,
    integral_dirac]
  simp only [residual, constCut, Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty,
    sub_zero, mul_one]
  rw [pL_eq (by norm_num [hRoot, rootT0])]
  rfl

theorem level1_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 5) : 1 / 2 ≤ level1 x :=
  (capV1_ge_half h0 h1).trans (le_max_left _ _)

theorem rootU1_eq {z : ℝ} (hz1 : z ≤ 31 / 200) :
    upperDensity (rootD1 hRoot z) (constCut hRoot) (fun t => level1 (t 0)) =
      4 * ∫ x in Ico hRoot z, rrQ x := by
  unfold upperDensity
  congr 1
  have hm : MeasurableSet (rootD1 hRoot z) := by
    rw [rootD1_eq]; exact measurableSet_singleDomain _ _
  rw [setIntegral_congr_fun hm (g := fun t => rrQ (t 0)) fun t ht => ?_]
  · exact int_rootD1 z rrQ
  · rw [rootD1_eq] at ht
    obtain ⟨a, b⟩ := ht
    have := level1_ge (hRoot_pos.le.trans a) (by linarith)
    simp only [residual, constCut, Fin.sum_univ_one, Fin.prod_univ_one]
    rw [rrQ, pU_eq]
    rw [le_div_iff₀ hRoot_pos]; norm_num [hRoot] at a ⊢; linarith

theorem rootL2_eq {z : ℝ} (hz1 : z ≤ 31 / 200) :
    lowerDensity (rootD2 hRoot z ∩ pos2 δRoot) (constCut hRoot) (fun t => level2 (t 0) (t 1)) =
      4 * ∫ x in Ico hRoot z, ∫ y in Ico hRoot x, rrA x y := by
  unfold lowerDensity
  congr 1
  have hm := (measurableSet_rootD2 z).inter measurableSet_pos2
  rw [setIntegral_congr_fun hm (g := fun t => rrNh (t 0) (t 1)) fun t ht => ?_]
  · rw [← setIntegral_indicator measurableSet_pos2]
    have hI : IntegrableOn (fun t : Fin 2 → ℝ => rrA (t 0) (t 1)) (rootD2 hRoot z) := by
      refine integrableOn_of_bdd (measurableSet_rootD2 z) (bounded_rootD2 (by linarith))
        (meas_rrA (measurable_pi_apply 0) (measurable_pi_apply 1)) (C := rootKc) fun t ht => ?_
      obtain ⟨a, b, c, d⟩ := mem_rootD2.mp ht
      exact bnd_rrA a c
    rw [← int_rootD2 z hI]
    refine setIntegral_congr_fun (measurableSet_rootD2 z) fun t _ => ?_
    simp only [indicator_apply, rrA]
    rfl
  · obtain ⟨a, b, c, d⟩ := mem_rootD2.mp ht.1
    have hp : t 0 + 3 * t 1 + δRoot < level2 (t 0) (t 1) := ht.2
    have hδ : (0 : ℝ) < δRoot := by norm_num [δRoot]
    simp only [residual, constCut, Fin.sum_univ_two, Fin.prod_univ_two]
    rw [rrNh, pL_eq, sub_sub]
    rw [le_div_iff₀ hRoot_pos]; linarith [hRoot_pos]

theorem rootU3_eq {z : ℝ} (hz1 : z ≤ 31 / 200) :
    upperDensity (rootD3 hRoot z δRoot) lastCut (fun t => level3 (t 0) (t 1) (t 2)) =
      4 * ∫ x in Ico hRoot z, ∫ y in Ico hRoot x, rrC x y := by
  unfold upperDensity
  congr 1
  have m0 : Measurable fun t : Fin 3 → ℝ => t 0 := measurable_pi_apply 0
  have m1 : Measurable fun t : Fin 3 → ℝ => t 1 := measurable_pi_apply 1
  have m2 : Measurable fun t : Fin 3 → ℝ => t 2 := measurable_pi_apply 2
  rw [setIntegral_congr_fun (measurableSet_rootD3 z)
    (g := fun t => rrU3 (t 0) (t 1) (t 2)) fun t ht => ?_]
  · have hf : IntegrableOn (fun t : Fin 3 → ℝ => rrU3 (t 0) (t 1) (t 2)) (rootD3 hRoot z δRoot) :=
      integrableOn_of_bdd (measurableSet_rootD3 z) (bounded_rootD3 z hz1) (meas_rrU3 m0 m1 m2)
        (C := rootKc) fun t ht => by
          obtain ⟨⟨a, b, c, d⟩, e, f, g⟩ := mem_rootD3.mp ht
          exact bnd_rrU3 a c f
    have hmC : Measurable fun t : Fin 2 → ℝ => rrC (t 0) (t 1) :=
      meas_rrC.comp (f := fun t : Fin 2 → ℝ => (t 0, t 1))
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
    have hz1' : z ≤ 1 := by linarith
    have hg : IntegrableOn (fun t : Fin 2 → ℝ => rrC (t 0) (t 1)) (rootD2 hRoot z) := by
      refine integrableOn_of_bdd (measurableSet_rootD2 z) (bounded_rootD2 hz1') hmC (C := rootKc)
        fun t ht => ?_
      obtain ⟨a, b, c, d⟩ := mem_rootD2.mp ht
      exact bnd_rrC a (by linarith [hRoot_pos])
    exact int_rootD3 z hf hg
  · obtain ⟨⟨a, b, c, d⟩, e, f, g⟩ := mem_rootD3.mp ht
    have h3 := level3_ge_level2 (t 0) (t 1) (t 2)
    have hδ : (0 : ℝ) < δRoot := by norm_num [δRoot]
    have hu : 0 < t 2 := hRoot_pos.trans_le f
    have e2 : t (Fin.last 2) = t 2 := rfl
    simp only [residual, lastCut, Fin.sum_univ_three, Fin.prod_univ_three, e2]
    rw [rrU3, pU_eq]
    · congr 1
      · congr 2; ring
    · rw [le_div_iff₀ hu]; linarith

end Goldbach1745928.V7.Weight
