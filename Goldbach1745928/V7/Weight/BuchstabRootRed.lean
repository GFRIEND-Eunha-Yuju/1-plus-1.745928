import Goldbach1745928.V7.Weight.BuchstabRootRed2

/-!
# Exact reduction of the root tree (formula (B); eunha2)

`rootTreeDensity z = rootBase z + rootG1 z + rootG2 z + rootG3 z − rootStrip z`, and the
sign/size facts used by the final certificates.
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set
open scoped Classical

theorem setInt_Ico_eq {p q : ℝ} (f : ℝ → ℝ) (hpq : p ≤ q) :
    ∫ x in Ico p q, f x = ∫ x in p..q, f x := by
  rw [intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo,
    integral_Ico_eq_integral_Ioo]

/-! ## Formula (B) at the three levels -/

theorem rootF1 {z : ℝ} (hz : hRoot < z) (hz1 : z ≤ 31 / 200) :
    pL (rootT0 / hRoot) / hRoot = pL (rootT0 / z) / z + ∫ x in Ico hRoot z, rrP x := by
  have hz0 : 0 < z := hRoot_pos.trans hz
  have h2 : 2 < rootT0 / z := by rw [lt_div_iff₀ hz0]; norm_num [rootT0]; linarith
  have hB := lowerB hRoot_pos hz.le h2
  rw [setIntegral_congr_fun measurableSet_Ico
    (g := fun u => pU (rootT0 / u - 1) / u ^ 2) fun u hu => ?_]
  · rw [setInt_Ico_eq _ hz.le]; linarith
  · have hu0 : 0 < u := hRoot_pos.trans_le hu.1
    simp only [rrP]
    rw [div_sub_one hu0.ne']

theorem rootF2 {x : ℝ} (hx : hRoot ≤ x) (hx1 : x < 31 / 200) :
    rrQ x = rrB x + ∫ y in Ico hRoot x, rrM x y := by
  have hx0 : 0 < x := hRoot_pos.trans_le hx
  have hL := level1_ge hx0.le (by linarith)
  have h2 : 2 < (level1 x - x) / x := by rw [lt_div_iff₀ hx0]; linarith
  have hB := upperB hRoot_pos hx h2
  rw [setIntegral_congr_fun measurableSet_Ico
    (g := fun y => (1 / x) * (pL ((level1 x - x) / y - 1) / y ^ 2)) fun y hy => ?_]
  · rw [integral_const_mul, setInt_Ico_eq _ hx, ← hB]
    unfold rrQ rrB
    have := hRoot_pos
    field_simp
    ring
  · have hy0 : 0 < y := hRoot_pos.trans_le hy.1
    simp only [rrM]
    rw [div_sub_one hy0.ne', sub_sub]
    field_simp

theorem rootF3 {x y : ℝ} (hy : hRoot ≤ y) (hyx : y < x) (hp : rootPos2 x y) :
    rrNh x y = rrNy x y + ∫ u in Ico hRoot y, rrU2 x y u := by
  have hy0 : 0 < y := hRoot_pos.trans_le hy
  have hx0 : 0 < x := hy0.trans hyx
  have hδ : (0 : ℝ) < δRoot := by norm_num [δRoot]
  have hp' : x + 3 * y + δRoot < level2 x y := hp
  have h2 : 2 < (level2 x y - x - y) / y := by rw [lt_div_iff₀ hy0]; linarith
  have hB := lowerB hRoot_pos hy h2
  rw [setIntegral_congr_fun measurableSet_Ico
    (g := fun u => (1 / (x * y)) * (pU ((level2 x y - x - y) / u - 1) / u ^ 2)) fun u hu => ?_]
  · rw [integral_const_mul, setInt_Ico_eq _ hy, ← hB]
    unfold rrNh rrNy
    have := hRoot_pos
    field_simp
    ring
  · have hu0 : 0 < u := hRoot_pos.trans_le hu.1
    simp only [rrU2]
    rw [div_sub_one hu0.ne']
    field_simp

/-! ## Pointwise identities -/

theorem rootY {x y : ℝ} (hy : y ∈ Ico hRoot x) :
    rrA x y - rrC x y - rrM x y = rootK2 x y + rrE x y - rootKS x y := by
  have hy0 : 0 < y := hRoot_pos.trans_le hy.1
  have hx : hRoot ≤ x := hy.1.trans hy.2.le
  by_cases hp : rootPos2 x y
  · have i2 : IntegrableOn (fun u => rrU2 x y u) (Ico hRoot y) :=
      intIco (meas_rrU2 measurable_const measurable_const measurable_id)
        fun u hu => bnd_rrU2 hx hy.1 hu.1
    have i3 : IntegrableOn (fun u => rrU3 x y u) (Ico hRoot y) :=
      intIco (meas_rrU3 measurable_const measurable_const measurable_id)
        fun u hu => bnd_rrU3 hx hy.1 hu.1
    have hE : rrE x y = (∫ u in Ico hRoot y, rrU2 x y u) - ∫ u in Ico hRoot y, rrU3 x y u := by
      rw [← integral_sub i2 i3]
      refine setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
      simp only [rootK3, rrU2, rrU3, if_pos hp, sub_div]
    have hF := rootF3 hy.1 hy.2 hp
    simp only [rrA, rrC, rootK2, rootKS, if_pos hp, hE, hF, rrNy, rrM, sub_div]
    ring
  · have hE : rrE x y = 0 := by
      unfold rrE
      rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => (0 : ℝ)) fun u _ => by
        simp only [rootK3, if_neg hp]]
      simp
    simp only [rrA, rrC, rootK2, rootKS, if_neg hp, hE, rrM]
    ring

theorem mY {F : ℝ → ℝ → ℝ} (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) (x : ℝ) :
    Measurable fun y => F x y :=
  hF.comp (f := Prod.mk x) measurable_prodMk_left

theorem m2 {F : ℝ → ℝ → ℝ}
    (hF : ∀ {a b : ℝ × ℝ → ℝ}, Measurable a → Measurable b → Measurable fun p => F (a p) (b p)) :
    Measurable fun p : ℝ × ℝ => F p.1 p.2 :=
  hF measurable_fst measurable_snd

theorem rootX {x z : ℝ} (hz1 : z ≤ 31 / 200) (hx : x ∈ Ico hRoot z) :
    rrP x - rrQ x + (∫ y in Ico hRoot x, rrA x y) - (∫ y in Ico hRoot x, rrC x y) =
      rootK1 x + (∫ y in Ico hRoot x, rootK2 x y) + (∫ y in Ico hRoot x, rrE x y) -
        ∫ y in Ico hRoot x, rootKS x y := by
  have hx1 : x < 31 / 200 := by linarith [hx.2]
  have hx2 : x ≤ hRoot + 1 := by linarith [hRoot_pos]
  have hyb : ∀ y ∈ Ico hRoot x, y ≤ hRoot + 1 := fun y hy => by linarith [hy.2]
  have iA : IntegrableOn (fun y => rrA x y) (Ico hRoot x) :=
    intIco (mY (m2 meas_rrA) x) fun y hy => bnd_rrA hx.1 hy.1
  have iC : IntegrableOn (fun y => rrC x y) (Ico hRoot x) :=
    intIco (mY meas_rrC x) fun y hy => bnd_rrC hx.1 (hyb y hy)
  have iM : IntegrableOn (fun y => rrM x y) (Ico hRoot x) :=
    intIco (mY (m2 meas_rrM) x) fun y hy => bnd_rrM hx.1 hy.1
  have i2 : IntegrableOn (fun y => rootK2 x y) (Ico hRoot x) :=
    intIco (mY (m2 meas_rootK2) x) fun y hy => bnd_rootK2 hx.1 hy.1
  have iE : IntegrableOn (fun y => rrE x y) (Ico hRoot x) :=
    intIco (mY meas_rrE x) fun y hy => bnd_rrE hx.1 (hyb y hy)
  have iS : IntegrableOn (fun y => rootKS x y) (Ico hRoot x) :=
    intIco (mY (m2 meas_rootKS) x) fun y hy => bnd_rootKS hx.1 hy.1
  have key : (∫ y in Ico hRoot x, rrA x y) - (∫ y in Ico hRoot x, rrC x y) -
      (∫ y in Ico hRoot x, rrM x y) = (∫ y in Ico hRoot x, rootK2 x y) +
        (∫ y in Ico hRoot x, rrE x y) - ∫ y in Ico hRoot x, rootKS x y := by
    rw [← integral_sub iA iC, ← integral_sub (f := fun y => rrA x y - rrC x y) (iA.sub iC) iM,
      ← integral_add i2 iE, ← integral_sub (f := fun y => rootK2 x y + rrE x y) (i2.add iE) iS]
    exact setIntegral_congr_fun measurableSet_Ico fun y hy => rootY hy
  have hF := rootF2 hx.1 hx1
  have hK : rootK1 x = rrP x - rrB x := by simp only [rootK1, rrP, rrB, sub_div]
  rw [hF, hK]
  linarith

theorem intX {F : ℝ → ℝ → ℝ} (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) {z : ℝ}
    (hz1 : z ≤ 31 / 200)
    (hb : ∀ x y, hRoot ≤ x → x < 31 / 200 → y ∈ Ico hRoot x → |F x y| ≤ rootKc) :
    IntegrableOn (fun x => ∫ y in Ico hRoot x, F x y) (Ico hRoot z) :=
  intIco (meas_int2 hF) fun x hx =>
    absIco (by linarith [hx.2, hRoot_pos]) fun y hy => hb x y hx.1 (by linarith [hx.2]) hy

/-! ## The reduction -/

theorem rootTreeDensity_eq {z : ℝ} (hz : hRoot < z) (hz1 : z ≤ 31 / 200) :
    rootTreeDensity z = rootBase z + rootG1 z + rootG2 z + rootG3 z - rootStrip z := by
  have hyb : ∀ x y, x < 31 / 200 → y ∈ Ico hRoot x → y ≤ hRoot + 1 := fun x y hx hy => by
    linarith [hy.2, hRoot_pos]
  have iP : IntegrableOn rrP (Ico hRoot z) :=
    intIco (meas_rrP measurable_id) fun x hx => bnd_rrP hx.1
  have iQ : IntegrableOn rrQ (Ico hRoot z) :=
    intIco (meas_rrQ measurable_id) fun x hx => bnd_rrQ hx.1
  have i1 : IntegrableOn rootK1 (Ico hRoot z) :=
    intIco (meas_rootK1 measurable_id) fun x hx => bnd_rootK1 hx.1
  have iA := intX (m2 meas_rrA) hz1 fun x y hx _ hy => bnd_rrA hx hy.1
  have iC := intX meas_rrC hz1 fun x y hx hx1 hy => bnd_rrC hx (hyb x y hx1 hy)
  have i2 := intX (m2 meas_rootK2) hz1 fun x y hx _ hy => bnd_rootK2 hx hy.1
  have iE := intX meas_rrE hz1 fun x y hx hx1 hy => bnd_rrE hx (hyb x y hx1 hy)
  have iS := intX (m2 meas_rootKS) hz1 fun x y hx _ hy => bnd_rootKS hx hy.1
  have key : (∫ x in Ico hRoot z, rrP x) - (∫ x in Ico hRoot z, rrQ x) +
      (∫ x in Ico hRoot z, ∫ y in Ico hRoot x, rrA x y) -
      (∫ x in Ico hRoot z, ∫ y in Ico hRoot x, rrC x y) =
      (∫ x in Ico hRoot z, rootK1 x) + (∫ x in Ico hRoot z, ∫ y in Ico hRoot x, rootK2 x y) +
      (∫ x in Ico hRoot z, ∫ y in Ico hRoot x, rrE x y) -
      ∫ x in Ico hRoot z, ∫ y in Ico hRoot x, rootKS x y := by
    rw [← integral_sub iP iQ, ← integral_add (f := fun x => rrP x - rrQ x) (iP.sub iQ) iA,
      ← integral_sub (f := fun x => rrP x - rrQ x + ∫ y in Ico hRoot x, rrA x y)
        ((iP.sub iQ).add iA) iC, ← integral_add i1 i2,
      ← integral_add (f := fun x => rootK1 x + ∫ y in Ico hRoot x, rootK2 x y) (i1.add i2) iE,
      ← integral_sub (f := fun x => rootK1 x + (∫ y in Ico hRoot x, rootK2 x y) +
        ∫ y in Ico hRoot x, rrE x y) ((i1.add i2).add iE) iS]
    exact setIntegral_congr_fun measurableSet_Ico fun x hx => rootX hz1 hx
  have e3 : rootG3 z = 4 * ∫ x in Ico hRoot z, ∫ y in Ico hRoot x, rrE x y := rfl
  have eB : rootBase z = 4 * (pL (rootT0 / z) / z) := mul_div_assoc _ _ _
  unfold rootTreeDensity
  rw [rootL0_eq, rootU1_eq hz1, rootL2_eq hz1, rootU3_eq hz1, rootF1 hz hz1, e3, eB]
  unfold rootG1 rootG2 rootStrip
  linarith

/-! ## Signs of `G₂`, `G₃` -/

theorem rootG2_nonneg {z : ℝ} (_hz : hRoot < z) (_hz1 : z ≤ 31 / 200) : 0 ≤ rootG2 z := by
  unfold rootG2
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ico fun x hx =>
    setIntegral_nonneg measurableSet_Ico fun y hy => ?_)
  have hy0 : 0 < y := hRoot_pos.trans_le hy.1
  have hx0 : 0 < x := hy0.trans hy.2
  unfold rootK2
  split_ifs
  · refine div_nonneg (sub_nonneg.mpr (pL_mono (div_le_div_of_nonneg_right ?_ hy0.le)))
      (by positivity)
    have : level1 x ≤ level2 x y := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  · exact le_rfl

theorem rootG3_nonneg {z : ℝ} (_hz : hRoot < z) (_hz1 : z ≤ 31 / 200) : 0 ≤ rootG3 z := by
  unfold rootG3
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ico fun x hx =>
    setIntegral_nonneg measurableSet_Ico fun y hy =>
      setIntegral_nonneg measurableSet_Ico fun u hu => ?_)
  have hu0 : 0 < u := hRoot_pos.trans_le hu.1
  have hy0 : 0 < y := hu0.trans hu.2
  have hx0 : 0 < x := hy0.trans hy.2
  unfold rootK3
  split_ifs
  · refine div_nonneg (sub_nonneg.mpr (pU_anti (div_le_div_of_nonneg_right ?_ hu0.le)))
      (by positivity)
    linarith [level3_ge_level2 x y u]
  · exact le_rfl

/-! ## The strip -/

theorem pL_strip {s ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hs : s ≤ 2 + ε) : pL s ≤ ε / 2 := by
  unfold pL
  by_cases h2 : max s 1 ≤ 2
  · rw [cert_profileLower_of_le_two h2]; linarith
  · have hs2 : 2 < s := by
      by_contra hc
      exact h2 (max_le (not_lt.mp hc) (by norm_num))
    rw [max_eq_left (by linarith), cert_profileLower_eq hs2.le (by linarith)]
    have hl : Real.log (s - 1) ≤ s - 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s - 1 by linarith); linarith
    calc Real.log (s - 1) / s ≤ (s - 2) / s := div_le_div_of_nonneg_right hl (by linarith)
      _ ≤ (s - 2) / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ ε / 2 := by linarith


theorem rootKS_le {x y : ℝ} (hy : y ∈ Ico hRoot x) :
    rootKS x y ≤ δRoot / 2 / x * y ^ (-3 : ℤ) := by
  have hy0 : 0 < y := hRoot_pos.trans_le hy.1
  have hx0 : 0 < x := hy0.trans hy.2
  have hδ : (0 : ℝ) < δRoot := by norm_num [δRoot]
  unfold rootKS
  split_ifs with hp
  · positivity
  · have hp' : level2 x y ≤ x + 3 * y + δRoot := not_lt.mp hp
    have h12 : level1 x ≤ level2 x y := (le_max_left _ _).trans (le_max_left _ _)
    have hs : (level1 x - x - y) / y ≤ 2 + δRoot / y := by
      rw [div_le_iff₀ hy0, add_mul, div_mul_cancel₀ _ hy0.ne']; linarith
    have hε : δRoot / y ≤ 1 := by
      rw [div_le_one hy0]; have := hy.1; norm_num [δRoot, hRoot] at this ⊢; linarith
    have hb := pL_strip (div_nonneg hδ.le hy0.le) hε hs
    calc pL ((level1 x - x - y) / y) / (y * (x * y)) ≤ δRoot / y / 2 / (y * (x * y)) :=
          div_le_div_of_nonneg_right hb (by positivity)
      _ = δRoot / 2 / x * y ^ (-3 : ℤ) := by
          rw [zpow_neg, zpow_ofNat]; field_simp

theorem rootKS_inner {x : ℝ} (hx : hRoot ≤ x) :
    ∫ y in Ico hRoot x, rootKS x y ≤ δRoot / (4 * hRoot ^ 2) * x⁻¹ := by
  have hx0 : 0 < x := hRoot_pos.trans_le hx
  have hδ : (0 : ℝ) < δRoot := by norm_num [δRoot]
  have iS : IntegrableOn (fun y => rootKS x y) (Ico hRoot x) :=
    intIco (mY (m2 meas_rootKS) x) fun y hy => bnd_rootKS hx hy.1
  have iG : IntegrableOn (fun y => δRoot / 2 / x * y ^ (-3 : ℤ)) (Ico hRoot x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ico_subset_Icc_self
    exact continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id _ fun y hy =>
      Or.inl (ne_of_gt (hRoot_pos.trans_le hy.1)))
  have h0 : (0 : ℝ) ∉ uIcc hRoot x := by
    rw [uIcc_of_le hx]; exact fun h => absurd h.1 (not_le.mpr hRoot_pos)
  calc ∫ y in Ico hRoot x, rootKS x y ≤ ∫ y in Ico hRoot x, δRoot / 2 / x * y ^ (-3 : ℤ) :=
        setIntegral_mono_on iS iG measurableSet_Ico fun y hy => rootKS_le hy
    _ = δRoot / 2 / x * ((x ^ (-2 : ℤ) - hRoot ^ (-2 : ℤ)) / (-2)) := by
        rw [integral_const_mul, setInt_Ico_eq _ hx,
          integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
        norm_num
    _ ≤ δRoot / (4 * hRoot ^ 2) * x⁻¹ := by
        have hp : 0 ≤ δRoot / 2 / x * ((x ^ 2)⁻¹ / 2) := by positivity
        have hh := hRoot_pos
        rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
        have e : δRoot / 2 / x * (((x ^ 2)⁻¹ - (hRoot ^ 2)⁻¹) / (-2)) =
            δRoot / (4 * hRoot ^ 2) * x⁻¹ - δRoot / 2 / x * ((x ^ 2)⁻¹ / 2) := by
          field_simp; ring
        rw [e]; linarith

theorem log_lt_ten {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 78) : Real.log t < 10 := by
  rw [Real.log_lt_iff_lt_exp ht]
  have h2 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
  have e : Real.exp 10 = Real.exp 2 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have : (3 : ℝ) ^ 5 ≤ Real.exp 2 ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
  linarith

theorem rootStrip_le {z : ℝ} (hz : hRoot < z) (hz1 : z ≤ 31 / 200) :
    rootStrip z ≤ 1 / 10 ^ 6 := by
  have hz0 : 0 < z := hRoot_pos.trans hz
  have iS := intX (m2 meas_rootKS) hz1 fun x y hx _ hy => bnd_rootKS hx hy.1
  have iG : IntegrableOn (fun x => δRoot / (4 * hRoot ^ 2) * x⁻¹) (Ico hRoot z) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ico_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun y hy =>
      ne_of_gt (hRoot_pos.trans_le hy.1))
  have hle : ∫ x in Ico hRoot z, ∫ y in Ico hRoot x, rootKS x y ≤
      δRoot / (4 * hRoot ^ 2) * Real.log (z / hRoot) := by
    calc _ ≤ ∫ x in Ico hRoot z, δRoot / (4 * hRoot ^ 2) * x⁻¹ :=
          setIntegral_mono_on iS iG measurableSet_Ico fun x hx => rootKS_inner hx.1
      _ = _ := by
          rw [integral_const_mul, setInt_Ico_eq _ hz.le, integral_inv_of_pos hRoot_pos hz0]
  have hl := log_lt_ten (div_pos hz0 hRoot_pos)
    (by rw [div_le_iff₀ hRoot_pos]; norm_num [hRoot]; linarith)
  have hc : 0 ≤ δRoot / (4 * hRoot ^ 2) := by norm_num [δRoot, hRoot]
  have hm := mul_le_mul_of_nonneg_left hl.le hc
  have e : 4 * (δRoot / (4 * hRoot ^ 2) * 10) ≤ 1 / 10 ^ 6 := by norm_num [δRoot, hRoot]
  unfold rootStrip
  linarith

end Goldbach1745928.V7.Weight
