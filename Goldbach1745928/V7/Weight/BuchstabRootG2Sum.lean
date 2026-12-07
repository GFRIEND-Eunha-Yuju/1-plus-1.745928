import Goldbach1745928.V7.Weight.BuchstabRootG2Strip

/-!
# `rootG2`: strip sums bound the outer integral (eunha2)
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral
open scoped Classical

def g2Sum : ℕ → List G2D → ℚ
  | _, [] => 0
  | i, d :: ds => g2strip i d * g2DX + g2Sum (i + 1) ds

theorem g2Sum_append (L1 L2 : List G2D) : ∀ i : ℕ,
    g2Sum i (L1 ++ L2) = g2Sum i L1 + g2Sum (i + L1.length) L2 := by
  induction L1 with
  | nil => intro i; simp [g2Sum]
  | cons d ds ih =>
    intro i
    simp only [List.cons_append, g2Sum, ih, List.length_cons]
    rw [show i + 1 + ds.length = i + (ds.length + 1) by omega]
    ring

/-- The inner integral. -/
noncomputable def g2F (x : ℝ) : ℝ := ∫ y in Ico hRoot x, rootK2 x y

theorem g2_meas_paramIco {F : ℝ → ℝ → ℝ} (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) (c : ℝ) :
    Measurable fun x => ∫ u in Ico c x, F x u := by
  have e : ∀ x, ∫ u in Ico c x, F x u =
      ∫ u in univ, (if c ≤ u ∧ u < x then F x u else 0) := fun x => by
    rw [Measure.restrict_univ, ← MeasureTheory.integral_indicator measurableSet_Ico]
    congr 1; funext u; simp [indicator, mem_Ico]
  simp_rw [e]
  have hG : Measurable fun p : ℝ × ℝ => if c ≤ p.2 ∧ p.2 < p.1 then F p.1 p.2 else 0 :=
    Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)) hF measurable_const
  exact (hG.stronglyMeasurable.integral_prod_right (ν := volume.restrict univ)).measurable

theorem g2F_meas : Measurable g2F :=
  g2_meas_paramIco (F := rootK2) (g2_meas_rootK2 measurable_fst measurable_snd) hRoot

theorem g2F_abs {x : ℝ} (hx : hRoot ≤ x) (hx1 : x ≤ 1) :
    |g2F x| ≤ profC / (hRoot * (hRoot * hRoot)) := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ico hRoot x)
    (f := fun y => rootK2 x y) measure_Ico_lt_top
    (fun u hu => by rw [Real.norm_eq_abs]; exact g2_rootK2_abs hx hu.1)
  rw [Real.norm_eq_abs, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal'] at h
  refine h.trans ?_
  have hC : 0 ≤ profC / (hRoot * (hRoot * hRoot)) :=
    div_nonneg (by linarith [pL_bounds 0]) (by norm_num [hRoot])
  have : max (x - hRoot) 0 ≤ 1 := max_le (by linarith [show (0:ℝ) < hRoot by norm_num [hRoot]])
    zero_le_one
  calc _ ≤ profC / (hRoot * (hRoot * hRoot)) * 1 := mul_le_mul_of_nonneg_left this hC
    _ = _ := mul_one _

theorem g2F_int {a b : ℝ} (ha : hRoot ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable g2F volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := profC / (hRoot * (hRoot * hRoot)))
    measure_Icc_lt_top.ne g2F_meas.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact g2F_abs (ha.trans hx.1) (hx.2.trans hb)

theorem g2F_nonneg {x : ℝ} (hx : hRoot ≤ x) : 0 ≤ g2F x := by
  have hh : (0 : ℝ) < hRoot := by norm_num [hRoot]
  exact setIntegral_nonneg measurableSet_Ico fun y hy =>
    g2_rootK2_nonneg (hh.trans_le hx) (hh.trans_le hy.1)

theorem g2x_succ (i : ℕ) : ((g2x (i + 1) : ℚ) : ℝ) = g2x i + 1 / 20000 := by
  unfold g2x g2X0 g2DX; push_cast; ring

theorem g2Sum_le : ∀ (L : List G2D) (i : ℕ), i + L.length ≤ 18000 →
    (g2Sum i L : ℝ) ≤ ∫ x in (g2x i : ℝ)..(g2x (i + L.length)), g2F x
  | [], i, _ => by simp [g2Sum]
  | d :: ds, i, hl => by
    simp only [List.length_cons] at hl
    have ih := g2Sum_le ds (i + 1) (by omega)
    have e : i + (ds.length + 1) = i + 1 + ds.length := by omega
    simp only [g2Sum, List.length_cons, e]
    have hxi := g2x_ge i
    have hub : ∀ j : ℕ, j ≤ 18000 → ((g2x j : ℚ) : ℝ) ≤ 1 := fun j hj => by
      have : (j : ℝ) ≤ 18000 := by exact_mod_cast hj
      unfold g2x g2X0 g2DX; push_cast; linarith
    have hmono : ∀ j k : ℕ, j ≤ k → ((g2x j : ℚ) : ℝ) ≤ g2x k := fun j k h => by
      have : (j : ℝ) ≤ k := by exact_mod_cast h
      unfold g2x g2X0 g2DX; push_cast; linarith
    have hh : hRoot ≤ ((g2x i : ℚ) : ℝ) := by unfold hRoot; linarith
    have i1 := g2F_int hh (hmono i (i + 1) (by omega)) (hub _ (by omega))
    have i2 := g2F_int (hh.trans (hmono i (i + 1) (by omega)))
      (hmono (i + 1) (i + 1 + ds.length) (by omega)) (hub _ (by omega))
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have hs : (g2strip i d : ℝ) * (1 / 20000) ≤ ∫ x in (g2x i : ℝ)..(g2x (i + 1)), g2F x := by
      have := intervalIntegral.integral_mono_on (f := fun _ => (g2strip i d : ℝ))
        (hmono i (i + 1) (by omega)) intervalIntegrable_const i1
        (fun x hx => g2strip_le i d hx)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [g2x_succ] at this ⊢
      linarith
    push_cast
    unfold g2DX at *
    push_cast
    linarith

end Goldbach1745928.V7.Weight
