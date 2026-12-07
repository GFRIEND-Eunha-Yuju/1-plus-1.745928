import Goldbach1745928.V7.Weight.BuchstabRGCellInt
import Goldbach1745928.V7.Weight.BuchstabPGChain
import Goldbach1745928.V7.Weight.BuchstabRootRed

/-!
# Grid sums of the root-gain cell bounds (eunha2)

`Σ_{i,j,k} rgVal (G.box i j k) ≤ ∫∫∫ rgKf` over the grid box.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set Finset
open scoped Classical

/-! ## Integrability -/

theorem rgKf_eq (x y u : ℝ) : rgKf x y u =
    if hRoot ≤ y ∧ y < x ∧ hRoot ≤ u ∧ u < y then rootK3 x y u else 0 := rfl

theorem measurable_rgK3 : Measurable fun p : (ℝ × ℝ) × ℝ => rgKf p.1.1 p.1.2 p.2 := by
  have m1 : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.1 := measurable_fst.fst
  have m2 : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.2 := measurable_fst.snd
  have m3 : Measurable fun p : (ℝ × ℝ) × ℝ => p.2 := measurable_snd
  have hs : MeasurableSet {p : (ℝ × ℝ) × ℝ | hRoot ≤ p.1.2 ∧ p.1.2 < p.1.1 ∧ hRoot ≤ p.2 ∧
      p.2 < p.1.2} :=
    (measurableSet_le measurable_const m2).inter ((measurableSet_lt m2 m1).inter
      ((measurableSet_le measurable_const m3).inter (measurableSet_lt m3 m2)))
  exact Measurable.ite hs (meas_rootK3 m1 m2 m3) measurable_const

theorem rgKf_abs (x y u : ℝ) : |rgKf x y u| ≤ rootKc := by
  unfold rgKf
  split_ifs with h
  · obtain ⟨hy, hyx, hu, huy⟩ := h
    exact bnd_rootK3 (hy.trans hyx.le) hy hu
  · simpa using rootKc_nonneg

theorem rgKf_nonneg (x y u : ℝ) : 0 ≤ rgKf x y u := by
  unfold rgKf
  split_ifs with h
  · obtain ⟨hy, hyx, hu, huy⟩ := h
    have hu0 : 0 < u := hRoot_pos.trans_le hu
    have hy0 : 0 < y := hu0.trans huy
    have hx0 : 0 < x := hy0.trans hyx
    unfold rootK3
    split_ifs
    · refine div_nonneg (sub_nonneg.mpr (pU_anti (div_le_div_of_nonneg_right ?_ hu0.le)))
        (by positivity)
      linarith [level3_ge_level2 x y u]
    · exact le_rfl
  · exact le_rfl

theorem rgK_intU (x y p q : ℝ) : IntervalIntegrable (rgKf x y) volume p q :=
  ii_int (measurable_rgK3.comp (measurable_const.prodMk measurable_id :
    Measurable fun u : ℝ => ((x, y), u))) (rgKf_abs x y) p q

theorem rgK_measU {p q : ℝ} (hpq : p ≤ q) :
    Measurable fun z : ℝ × ℝ => ∫ u in p..q, rgKf z.1 z.2 u :=
  ii_meas (F := fun (z : ℝ × ℝ) u => rgKf z.1 z.2 u) measurable_rgK3 hpq

theorem rgK_intY (x : ℝ) {p q : ℝ} (hpq : p ≤ q) (r s : ℝ) :
    IntervalIntegrable (fun y => ∫ u in p..q, rgKf x y u) volume r s :=
  ii_int ((rgK_measU hpq).comp (measurable_const.prodMk measurable_id :
    Measurable fun y : ℝ => (x, y))) (fun y => ii_bdd (rgKf_abs x y) hpq) r s

theorem rgK_intX {p q r s : ℝ} (hpq : p ≤ q) (hrs : r ≤ s) (a b : ℝ) :
    IntervalIntegrable (fun x => ∫ y in r..s, ∫ u in p..q, rgKf x y u) volume a b := by
  refine ii_int (ii_meas (F := fun x y => ∫ u in p..q, rgKf x y u) (rgK_measU hpq) hrs)
    (C := rootKc * (q - p) * (s - r)) (fun x => ?_) a b
  exact ii_bdd (fun y => ii_bdd (rgKf_abs x y) hpq) hrs

/-! ## One cell -/

theorem rg_cell3 {br : Bool} {B : ZBox} (hok : rgOk br B = true) :
    pgVol B * (rgC br B).val (B.u0 / 80000) (B.u1 / 80000) (B.y0 / 80000) (B.y1 / 80000)
      (B.x0 / 80000) (B.x1 / 80000) ≤
      ∫ x in (B.x0 : ℝ) / 80000..B.x1 / 80000, ∫ y in (B.y0 : ℝ) / 80000..B.y1 / 80000,
        ∫ u in (B.u0 : ℝ) / 80000..B.u1 / 80000, rgKf x y u := by
  obtain ⟨-, d4, d6, d7⟩ := rgOk_box hok
  obtain ⟨hcP, hcN⟩ := rgC_c_nonneg hok
  have hM : (pgM : ℝ) = 80000 := by norm_num [pgM]
  have e4 : (B.u0 : ℝ) < B.u1 := by exact_mod_cast d4
  have e6 : (B.y0 : ℝ) < B.y1 := by exact_mod_cast d6
  have e7 : (B.x0 : ℝ) < B.x1 := by exact_mod_cast d7
  set u0 : ℝ := B.u0 / 80000
  set u1 : ℝ := B.u1 / 80000
  set y0 : ℝ := B.y0 / 80000
  set y1 : ℝ := B.y1 / 80000
  set x0 : ℝ := B.x0 / 80000
  set x1 : ℝ := B.x1 / 80000
  have hu : u0 < u1 := div_lt_div_of_pos_right e4 (by norm_num)
  have hy : y0 < y1 := div_lt_div_of_pos_right e6 (by norm_num)
  have hx : x0 < x1 := div_lt_div_of_pos_right e7 (by norm_num)
  set c := rgC br B
  have hY : ∀ x ∈ Ioo x0 x1, (u1 - u0) * ((y1 - y0) * c.psi u0 u1 y0 y1 x) ≤
      ∫ y in y0..y1, ∫ u in u0..u1, rgKf x y u := by
    intro x hx'
    have h1 := c.int_y hy hcP hcN ((cont_phi c u0 u1 x).intervalIntegrable _ _) (fun y _ => le_rfl)
    have h2 : ∫ y in y0..y1, (u1 - u0) * c.phi u0 u1 x y ≤ ∫ y in y0..y1, ∫ u in u0..u1, rgKf x y u :=
      intervalIntegral.integral_mono_on_of_le_Ioo hy.le
        ((continuous_const.mul (cont_phi c u0 u1 x)).intervalIntegrable _ _)
        (rgK_intY x hu.le _ _) fun y hy' => by
          have := rg_cell_u hok (x := x) (y := y)
            (by rw [hM]; have := hx'.1; simp only [x0] at this; linarith)
            (by rw [hM]; have := hx'.2; simp only [x1] at this; linarith)
            (by rw [hM]; have := hy'.1; simp only [y0] at this; linarith)
            (by rw [hM]; have := hy'.2; simp only [y1] at this; linarith) (rgK_intU x y _ _)
          exact this
    rw [intervalIntegral.integral_const_mul] at h2
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ u1 - u0)
    linarith
  have h1 := c.int_x (u0 := u0) (u1 := u1) (y0 := y0) (y1 := y1) hx hcP hcN
    ((cont_psi c u0 u1 y0 y1).intervalIntegrable _ _) (fun x _ => le_rfl)
  have h2 : ∫ x in x0..x1, (u1 - u0) * ((y1 - y0) * c.psi u0 u1 y0 y1 x) ≤
      ∫ x in x0..x1, ∫ y in y0..y1, ∫ u in u0..u1, rgKf x y u :=
    intervalIntegral.integral_mono_on_of_le_Ioo hx.le
      ((continuous_const.mul (continuous_const.mul (cont_psi c u0 u1 y0 y1))).intervalIntegrable _ _)
      (rgK_intX hu.le hy.le _ _) hY
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
  have ev : pgVol B = (x1 - x0) * ((y1 - y0) * (u1 - u0)) := by unfold pgVol; ring
  rw [ev]
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith : (0 : ℝ) ≤ y1 - y0)
    (by linarith : (0 : ℝ) ≤ u1 - u0))
  nlinarith

theorem rgK_cell_nonneg {a b c d p q : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hpq : p ≤ q) :
    0 ≤ ∫ x in a..b, ∫ y in c..d, ∫ u in p..q, rgKf x y u :=
  intervalIntegral.integral_nonneg hab fun x _ => intervalIntegral.integral_nonneg hcd
    fun y _ => intervalIntegral.integral_nonneg hpq fun u _ => rgKf_nonneg x y u

theorem rgVal_le_int (G : PGGrid) (i j k : ℕ) :
    (rgVal (G.box i j k) : ℝ) ≤
      ∫ x in pgXr G i..pgXr G (i + 1), ∫ y in pgYr G j..pgYr G (j + 1),
        ∫ u in pgUr G k..pgUr G (k + 1), rgKf x y u := by
  have h0 := rgK_cell_nonneg (pgXr_mono G (Nat.le_succ i)) (pgYr_mono G (Nat.le_succ j))
    (pgUr_mono G (Nat.le_succ k))
  have one : ∀ br, (rgVal1 br (G.box i j k) : ℝ) ≤
      ∫ x in pgXr G i..pgXr G (i + 1), ∫ y in pgYr G j..pgYr G (j + 1),
        ∫ u in pgUr G k..pgUr G (k + 1), rgKf x y u := by
    intro br
    refine (rgVal1_le br _).trans ?_
    split_ifs with hP
    · have h := rg_cell3 hP.1
      rw [box_x0, box_x1, box_y0, box_y1, box_u0, box_u1] at h
      simp only [box_x0, box_x1, box_y0, box_y1, box_u0, box_u1]
      exact h
    · exact h0
  unfold rgVal
  push_cast
  exact max_le (one true) (one false)

theorem rgVal_nonneg (B : ZBox) : 0 ≤ rgVal B :=
  (rgVal1_nonneg true B).trans (le_max_left _ _)

theorem rg_grid_le (G : PGGrid) :
    ((∑ i ∈ range G.NX, ∑ j ∈ range G.NY, ∑ k ∈ range G.NU, rgVal (G.box i j k) : ℚ) : ℝ) ≤
      ∫ x in pgXr G 0..pgXr G G.NX, ∫ y in pgYr G 0..pgYr G G.NY,
        ∫ u in pgUr G 0..pgUr G G.NU, rgKf x y u := by
  have hU := pgUr_mono G (Nat.zero_le G.NU)
  have hY := pgYr_mono G (Nat.zero_le G.NY)
  push_cast
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun i _ => rgK_intX hU hY _ _)]
  refine Finset.sum_le_sum fun i _ => ?_
  -- inner decomposition for fixed x
  have hin : ∀ x, ∫ y in pgYr G 0..pgYr G G.NY, ∫ u in pgUr G 0..pgUr G G.NU, rgKf x y u =
      ∑ j ∈ range G.NY, ∑ k ∈ range G.NU,
        ∫ y in pgYr G j..pgYr G (j + 1), ∫ u in pgUr G k..pgUr G (k + 1), rgKf x y u := by
    intro x
    rw [← intervalIntegral.sum_integral_adjacent_intervals (fun j _ => rgK_intY x hU _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∀ y, ∫ u in pgUr G 0..pgUr G G.NU, rgKf x y u =
        ∑ k ∈ range G.NU, ∫ u in pgUr G k..pgUr G (k + 1), rgKf x y u := fun y =>
      (intervalIntegral.sum_integral_adjacent_intervals (fun k _ => rgK_intU x y _ _)).symm
    simp_rw [e]
    exact intervalIntegral.integral_finsetSum fun k _ =>
      rgK_intY x (pgUr_mono G (Nat.le_succ k)) _ _
  simp_rw [hin]
  rw [intervalIntegral.integral_finsetSum fun j _ => ?_]
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      rgK_intX (pgUr_mono G (Nat.le_succ k)) (pgYr_mono G (Nat.le_succ j)) _ _]
    exact Finset.sum_le_sum fun k _ => rgVal_le_int G i j k
  · have := IntervalIntegrable.sum (range G.NU) fun k _ =>
      rgK_intX (pgUr_mono G (Nat.le_succ k)) (pgYr_mono G (Nat.le_succ j)) (pgXr G i)
        (pgXr G (i + 1))
    refine this.congr ?_
    intro x _; simp [Finset.sum_apply]

/-- The strip value of strip `i` with row data `rows`. -/
def rgStrip (G : PGGrid) (i : ℕ) (rows : List (ℕ × ℕ)) : ℚ :=
  pgRows (fun j k => rgVal (G.box i j k)) G.NU 0 rows

theorem rg_strip_le (G : PGGrid) (i : ℕ) (rows : List (ℕ × ℕ)) (hlen : rows.length ≤ G.NY) :
    rgStrip G i rows ≤ ∑ j ∈ range G.NY, ∑ k ∈ range G.NU, rgVal (G.box i j k) := by
  unfold rgStrip
  refine (pgRows_le (fun j k => rgVal_nonneg _) G.NU rows 0).trans ?_
  rw [zero_add, ← Finset.range_eq_Ico]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hlen)
    fun j _ _ => Finset.sum_nonneg fun k _ => rgVal_nonneg _

theorem rg_strips_le (G : PGGrid) (rows : ℕ → List (ℕ × ℕ)) (hlen : ∀ i, (rows i).length ≤ G.NY) :
    ((∑ i ∈ range G.NX, rgStrip G i (rows i) : ℚ) : ℝ) ≤
      ∫ x in pgXr G 0..pgXr G G.NX, ∫ y in pgYr G 0..pgYr G G.NY,
        ∫ u in pgUr G 0..pgUr G G.NU, rgKf x y u := by
  refine le_trans ?_ (rg_grid_le G)
  exact_mod_cast Finset.sum_le_sum fun i _ => rg_strip_le G i (rows i) (hlen i)

-- PLACEHOLDER_GRID

end Goldbach1745928.V7.Weight
