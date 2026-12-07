import Goldbach1745928.V7.Weight.BuchstabPGCellInt
import Goldbach1745928.V7.Weight.BuchstabPGGrid

/-!
# Grid sums of the pair-gain cell bounds (eunha2)

`Σ_{i,j,k} pgVal dm (G.box i j k) ≤ ∫∫∫ pgK dm` over the grid box: cell-wise second-order
bounds (`int_u`, `int_y`, `int_x`) summed level by level.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set Finset
open scoped Classical

attribute [fun_prop] continuous_pgG

/-! ## Integrability helpers -/

theorem ii_meas {X : Type*} [MeasurableSpace X] {F : X → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) {p q : ℝ} (hpq : p ≤ q) :
    Measurable fun x => ∫ u in p..q, F x u := by
  simp_rw [intervalIntegral.integral_of_le hpq]; exact meas_paramInt hF _

theorem ii_bdd {f : ℝ → ℝ} {C : ℝ} (hC : ∀ u, |f u| ≤ C) {p q : ℝ} (hpq : p ≤ q) :
    |∫ u in p..q, f u| ≤ C * (q - p) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (f := f) (C := C)
    fun u _ => by rw [Real.norm_eq_abs]; exact hC u
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ q - p)] at h; exact h

theorem ii_int {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (p q : ℝ) :
    IntervalIntegrable g volume p q :=
  (intervalIntegrable_const (c := C)).mono_fun hg.aestronglyMeasurable
    (ae_of_all _ fun x => by
      show ‖g x‖ ≤ ‖C‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hC x).trans (le_abs_self C))

theorem measurable_pgK3 (dm : ZDom) :
    Measurable fun p : (ℝ × ℝ) × ℝ => pgK dm p.1.1 p.1.2 p.2 := by
  have hm : Measurable fun p : (ℝ × ℝ) × ℝ => (![p.1.1, p.1.2, p.2] : Fin 3 → ℝ) := by
    refine measurable_pi_lambda _ fun i => ?_
    fin_cases i
    · exact measurable_fst.fst
    · exact measurable_fst.snd
    · exact measurable_snd
  exact (measurable_pgKt _ _ _ _).comp hm

section
variable {dm : ZDom} (hc : 0 < (zdR dm).2.2.1)
include hc

theorem pgK_abs (x y u : ℝ) : |pgK dm x y u| ≤ pgKC (zdR dm).2.2.1 := pgKf_abs_le hc x y u

theorem pgK_nonneg (x y u : ℝ) : 0 ≤ pgK dm x y u := pgKf_nonneg hc

theorem pgK_intU (x y p q : ℝ) : IntervalIntegrable (pgK dm x y) volume p q :=
  ii_int ((measurable_pgK3 dm).comp (measurable_const.prodMk measurable_id :
    Measurable fun u : ℝ => ((x, y), u))) (pgK_abs hc x y) p q

set_option linter.unusedSectionVars false in
theorem pgK_measU {p q : ℝ} (hpq : p ≤ q) :
    Measurable fun z : ℝ × ℝ => ∫ u in p..q, pgK dm z.1 z.2 u :=
  ii_meas (F := fun (z : ℝ × ℝ) u => pgK dm z.1 z.2 u) (measurable_pgK3 dm) hpq

theorem pgK_intY (x : ℝ) {p q : ℝ} (hpq : p ≤ q) (r s : ℝ) :
    IntervalIntegrable (fun y => ∫ u in p..q, pgK dm x y u) volume r s :=
  ii_int ((pgK_measU hc hpq).comp (measurable_const.prodMk measurable_id :
    Measurable fun y : ℝ => (x, y))) (fun y => ii_bdd (pgK_abs hc x y) hpq) r s

theorem pgK_intX {p q r s : ℝ} (hpq : p ≤ q) (hrs : r ≤ s) (a b : ℝ) :
    IntervalIntegrable (fun x => ∫ y in r..s, ∫ u in p..q, pgK dm x y u) volume a b := by
  refine ii_int (ii_meas (F := fun x y => ∫ u in p..q, pgK dm x y u) (pgK_measU hc hpq) hrs)
    (C := pgKC (zdR dm).2.2.1 * (q - p) * (s - r)) (fun x => ?_) a b
  exact ii_bdd (fun y => ii_bdd (pgK_abs hc x y) hpq) hrs

end

/-! ## Grid coordinates -/

noncomputable def pgXr (G : PGGrid) (i : ℕ) : ℝ := ((G.X0 : ℝ) + G.DX * i) / 80000
noncomputable def pgYr (G : PGGrid) (j : ℕ) : ℝ := ((G.Y0 : ℝ) + G.DY * j) / 80000
noncomputable def pgUr (G : PGGrid) (k : ℕ) : ℝ := ((G.U0 : ℝ) + G.DU * k) / 80000

section
variable (G : PGGrid) (i j k : ℕ)
theorem box_x0 : ((G.box i j k).x0 : ℝ) / 80000 = pgXr G i := by simp [PGGrid.box, pgXr]
theorem box_x1 : ((G.box i j k).x1 : ℝ) / 80000 = pgXr G (i + 1) := by simp [PGGrid.box, pgXr]
theorem box_y0 : ((G.box i j k).y0 : ℝ) / 80000 = pgYr G j := by simp [PGGrid.box, pgYr]
theorem box_y1 : ((G.box i j k).y1 : ℝ) / 80000 = pgYr G (j + 1) := by simp [PGGrid.box, pgYr]
theorem box_u0 : ((G.box i j k).u0 : ℝ) / 80000 = pgUr G k := by simp [PGGrid.box, pgUr]
theorem box_u1 : ((G.box i j k).u1 : ℝ) / 80000 = pgUr G (k + 1) := by simp [PGGrid.box, pgUr]
theorem pgXr_mono {i i' : ℕ} (h : i ≤ i') : pgXr G i ≤ pgXr G i' := by
  unfold pgXr; have : (i : ℝ) ≤ i' := by exact_mod_cast h
  have : (0 : ℝ) ≤ G.DX := by positivity
  apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
theorem pgYr_mono {j j' : ℕ} (h : j ≤ j') : pgYr G j ≤ pgYr G j' := by
  unfold pgYr; have : (j : ℝ) ≤ j' := by exact_mod_cast h
  have : (0 : ℝ) ≤ G.DY := by positivity
  apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
theorem pgUr_mono {k k' : ℕ} (h : k ≤ k') : pgUr G k ≤ pgUr G k' := by
  unfold pgUr; have : (k : ℝ) ≤ k' := by exact_mod_cast h
  have : (0 : ℝ) ≤ G.DU := by positivity
  apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
end

theorem pgC_c_nonneg {dm : ZDom} {B : ZBox} (h : pgOk dm B = true) :
    0 ≤ (pgC B).cP ∧ 0 ≤ (pgC B).cN := by
  obtain ⟨-, -, hE⟩ := pgOk_parts h
  simp only [pgExtraOk, decide_eq_true_eq] at hE
  exact ⟨by simp only [pgC, PGQ.toPGL]; exact_mod_cast hE.2.1,
    by simp only [pgC, PGQ.toPGL]; exact_mod_cast hE.2.2.1⟩

theorem cont_phi (c : PGL) (u0 u1 x : ℝ) : Continuous fun y => c.phi u0 u1 x y := by
  unfold PGL.phi PGL.N PGL.Q PGL.R; fun_prop

theorem cont_psi (c : PGL) (u0 u1 y0 y1 : ℝ) : Continuous fun x => c.psi u0 u1 y0 y1 x := by
  unfold PGL.psi PGL.N PGL.Q PGL.R; fun_prop

section
variable {dm : ZDom} (hc : 0 < (zdR dm).2.2.1) (G : PGGrid)
include hc

/-- `u`-level column term. -/
noncomputable def pgPhiK (dm : ZDom) (G : PGGrid) (i j k : ℕ) (x y : ℝ) : ℝ :=
  if pgP dm (G.box i j k) then
    (pgUr G (k + 1) - pgUr G k) * (pgC (G.box i j k)).phi (pgUr G k) (pgUr G (k + 1)) x y
  else 0

theorem pg_levU {i j : ℕ} {x y : ℝ} (hx0 : pgXr G i < x) (hx1 : x < pgXr G (i + 1))
    (hy0 : pgYr G j < y) (hy1 : y < pgYr G (j + 1)) :
    ∑ k ∈ range G.NU, pgPhiK dm G i j k x y ≤ ∫ u in pgUr G 0..pgUr G G.NU, pgK dm x y u := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => pgK_intU hc x y _ _)]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold pgPhiK
  split_ifs with hP
  · have hM : (pgM : ℝ) = 80000 := by norm_num [pgM]
    have a0 := box_x0 G i j k; have a1 := box_x1 G i j k
    have b0 := box_y0 G i j k; have b1 := box_y1 G i j k
    have h := pg_cell_u hP.1 (x := x) (y := y) (by rw [hM]; linarith) (by rw [hM]; linarith)
      (by rw [hM]; linarith) (by rw [hM]; linarith) (pgK_intU hc x y _ _)
    rwa [box_u0, box_u1] at h
  · exact intervalIntegral.integral_nonneg (pgUr_mono G (Nat.le_succ k))
      fun u _ => pgK_nonneg hc x y u

/-- `y`-level column term. -/
noncomputable def pgPsiK (dm : ZDom) (G : PGGrid) (i j k : ℕ) (x : ℝ) : ℝ :=
  if pgP dm (G.box i j k) then
    (pgUr G (k + 1) - pgUr G k) * ((pgYr G (j + 1) - pgYr G j) *
      (pgC (G.box i j k)).psi (pgUr G k) (pgUr G (k + 1)) (pgYr G j) (pgYr G (j + 1)) x)
  else 0

set_option linter.unusedSectionVars false in
theorem pgPhiK_int (i j k : ℕ) (x : ℝ) (p q : ℝ) :
    IntervalIntegrable (fun y => pgPhiK dm G i j k x y) volume p q := by
  unfold pgPhiK
  split_ifs
  · exact (continuous_const.mul (cont_phi _ _ _ x)).intervalIntegrable _ _
  · exact intervalIntegrable_const

theorem pg_levY {i : ℕ} {x : ℝ} (hx0 : pgXr G i < x) (hx1 : x < pgXr G (i + 1)) :
    ∑ j ∈ range G.NY, ∑ k ∈ range G.NU, pgPsiK dm G i j k x ≤
      ∫ y in pgYr G 0..pgYr G G.NY, ∫ u in pgUr G 0..pgUr G G.NU, pgK dm x y u := by
  have hU := pgUr_mono G (Nat.zero_le G.NU)
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun j _ => pgK_intY hc x hU _ _)]
  refine Finset.sum_le_sum fun j _ => ?_
  have hY := pgYr_mono G (Nat.le_succ j)
  calc ∑ k ∈ range G.NU, pgPsiK dm G i j k x
      ≤ ∑ k ∈ range G.NU, ∫ y in pgYr G j..pgYr G (j + 1), pgPhiK dm G i j k x y := by
        refine Finset.sum_le_sum fun k _ => ?_
        unfold pgPsiK pgPhiK
        by_cases hP : pgP dm (G.box i j k)
        · simp only [if_pos hP]
          rw [intervalIntegral.integral_const_mul]
          obtain ⟨hcP, hcN⟩ := pgC_c_nonneg hP.1
          have hYlt : pgYr G j < pgYr G (j + 1) := by
            have h := (pgOk_parts hP.1).1
            simp only [pgIntOk, Bool.and_eq_true, decide_eq_true_eq] at h
            have e := h.1.2.2.2.2.2.2.2.2.2.1
            have e' : ((G.box i j k).y0 : ℝ) < (G.box i j k).y1 := by exact_mod_cast e
            rw [← box_y0 G i j k, ← box_y1 G i j k]
            exact div_lt_div_of_pos_right e' (by norm_num)
          have h := (pgC (G.box i j k)).int_y hYlt hcP hcN
            ((cont_phi _ (pgUr G k) (pgUr G (k + 1)) x).intervalIntegrable _ _)
            (fun y _ => le_rfl)
          exact mul_le_mul_of_nonneg_left h (by linarith [pgUr_mono G (Nat.le_succ k)])
        · simp only [if_neg hP]; simp
    _ = ∫ y in pgYr G j..pgYr G (j + 1), ∑ k ∈ range G.NU, pgPhiK dm G i j k x y :=
        (intervalIntegral.integral_finsetSum fun k _ => pgPhiK_int hc G i j k x _ _).symm
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hY ?_ (pgK_intY hc x hU _ _)
          fun y hy => pg_levU hc G hx0 hx1 hy.1 hy.2
        have := IntervalIntegrable.sum (range G.NU) fun k _ => pgPhiK_int hc G i j k x
          (pgYr G j) (pgYr G (j + 1))
        refine this.congr ?_
        intro y _; simp [Finset.sum_apply]

end

section
variable {dm : ZDom} (hc : 0 < (zdR dm).2.2.1) (G : PGGrid)
include hc

/-- The real cell term. -/
noncomputable def pgCellR (dm : ZDom) (G : PGGrid) (i j k : ℕ) : ℝ :=
  if pgP dm (G.box i j k) then
    pgVol (G.box i j k) * (pgC (G.box i j k)).val (pgUr G k) (pgUr G (k + 1)) (pgYr G j)
      (pgYr G (j + 1)) (pgXr G i) (pgXr G (i + 1))
  else 0

set_option linter.unusedSectionVars false in
theorem pgPsiK_int (i j k : ℕ) (p q : ℝ) :
    IntervalIntegrable (fun x => pgPsiK dm G i j k x) volume p q := by
  unfold pgPsiK
  split_ifs
  · exact (continuous_const.mul (continuous_const.mul (cont_psi _ _ _ _ _))).intervalIntegrable _ _
  · exact intervalIntegrable_const

theorem pg_levX :
    ∑ i ∈ range G.NX, ∑ j ∈ range G.NY, ∑ k ∈ range G.NU, pgCellR dm G i j k ≤
      ∫ x in pgXr G 0..pgXr G G.NX, ∫ y in pgYr G 0..pgYr G G.NY,
        ∫ u in pgUr G 0..pgUr G G.NU, pgK dm x y u := by
  have hU := pgUr_mono G (Nat.zero_le G.NU)
  have hY := pgYr_mono G (Nat.zero_le G.NY)
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun i _ => pgK_intX hc hU hY _ _)]
  refine Finset.sum_le_sum fun i _ => ?_
  have hX := pgXr_mono G (Nat.le_succ i)
  have hint : IntervalIntegrable (fun x => ∑ j ∈ range G.NY, ∑ k ∈ range G.NU,
      pgPsiK dm G i j k x) volume (pgXr G i) (pgXr G (i + 1)) := by
    have := IntervalIntegrable.sum (range G.NY) fun j _ =>
      IntervalIntegrable.sum (range G.NU) fun k _ => pgPsiK_int hc G i j k (pgXr G i) (pgXr G (i + 1))
    refine this.congr ?_
    intro x _; simp [Finset.sum_apply]
  calc ∑ j ∈ range G.NY, ∑ k ∈ range G.NU, pgCellR dm G i j k
      ≤ ∑ j ∈ range G.NY, ∑ k ∈ range G.NU,
          ∫ x in pgXr G i..pgXr G (i + 1), pgPsiK dm G i j k x := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        unfold pgCellR pgPsiK
        by_cases hP : pgP dm (G.box i j k)
        · simp only [if_pos hP]
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          obtain ⟨hcP, hcN⟩ := pgC_c_nonneg hP.1
          have h := (pgOk_parts hP.1).1
          simp only [pgIntOk, Bool.and_eq_true, decide_eq_true_eq] at h
          have ex : ((G.box i j k).x0 : ℝ) < (G.box i j k).x1 := by
            exact_mod_cast h.1.2.2.2.2.2.2.2.2.2.2.1
          have hXlt : pgXr G i < pgXr G (i + 1) := by
            rw [← box_x0 G i j k, ← box_x1 G i j k]
            exact div_lt_div_of_pos_right ex (by norm_num)
          have hv := (pgC (G.box i j k)).int_x (u0 := pgUr G k) (u1 := pgUr G (k + 1))
            (y0 := pgYr G j) (y1 := pgYr G (j + 1)) hXlt hcP hcN
            ((cont_psi _ _ _ _ _).intervalIntegrable _ _) (fun x _ => le_rfl)
          have ev : pgVol (G.box i j k) = (pgXr G (i + 1) - pgXr G i) *
              ((pgYr G (j + 1) - pgYr G j) * (pgUr G (k + 1) - pgUr G k)) := by
            unfold pgVol
            rw [box_x0, box_x1, box_y0, box_y1, box_u0, box_u1]; ring
          rw [ev]
          have hu := pgUr_mono G (Nat.le_succ k)
          have hy := pgYr_mono G (Nat.le_succ j)
          have := mul_le_mul_of_nonneg_left hv
            (mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hu))
          nlinarith
        · simp only [if_neg hP]; simp
    _ = ∫ x in pgXr G i..pgXr G (i + 1), ∑ j ∈ range G.NY, ∑ k ∈ range G.NU,
          pgPsiK dm G i j k x := by
        rw [intervalIntegral.integral_finsetSum fun j _ => ?_]
        · refine Finset.sum_congr rfl fun j _ => ?_
          exact (intervalIntegral.integral_finsetSum fun k _ =>
            pgPsiK_int hc G i j k _ _).symm
        · have := IntervalIntegrable.sum (range G.NU) fun k _ =>
            pgPsiK_int hc G i j k (pgXr G i) (pgXr G (i + 1))
          refine this.congr ?_
          intro x _; simp [Finset.sum_apply]
    _ ≤ _ := intervalIntegral.integral_mono_on_of_le_Ioo hX hint (pgK_intX hc hU hY _ _)
          fun x hx => pg_levY hc G hx.1 hx.2

/-- The grid sum of the rational cell values. -/
theorem pg_grid_le :
    ((∑ i ∈ range G.NX, ∑ j ∈ range G.NY, ∑ k ∈ range G.NU, pgVal dm (G.box i j k) : ℚ) : ℝ) ≤
      ∫ x in pgXr G 0..pgXr G G.NX, ∫ y in pgYr G 0..pgYr G G.NY,
        ∫ u in pgUr G 0..pgUr G G.NU, pgK dm x y u := by
  refine le_trans ?_ (pg_levX hc G)
  push_cast
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  have h := pgVal_le dm (G.box i j k)
  rw [box_x0, box_x1, box_y0, box_y1, box_u0, box_u1] at h
  unfold pgCellR
  exact h

end

/-! ## Strip certificates ≤ grid sums -/

theorem pgVal_nonneg (dm : ZDom) (B : ZBox) : 0 ≤ pgVal dm B := by
  unfold pgVal pgPick
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2.le
  · exact le_rfl

theorem pgRun_eq (f : ℕ → ℚ) (a : ℕ) : ∀ n, pgRun f a n = ∑ k ∈ range n, f (a + k)
  | 0 => by simp [pgRun]
  | n + 1 => by rw [pgRun, pgRun_eq f a n, Finset.sum_range_succ]

theorem pgRun_le {f : ℕ → ℚ} (hf : ∀ k, 0 ≤ f k) (lo hi NU : ℕ) :
    pgRun f lo (min hi NU - lo) ≤ ∑ k ∈ range NU, f k := by
  rw [pgRun_eq, ← Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hf k
  intro k hk
  simp only [Finset.mem_Ico] at hk
  simp only [Finset.mem_range]
  omega

theorem pgRows_le {f : ℕ → ℕ → ℚ} (hf : ∀ j k, 0 ≤ f j k) (NU : ℕ) :
    ∀ (rows : List (ℕ × ℕ)) (j0 : ℕ),
      pgRows f NU j0 rows ≤ ∑ j ∈ Finset.Ico j0 (j0 + rows.length), ∑ k ∈ range NU, f j k
  | [], j0 => by simp [pgRows]
  | r :: rs, j0 => by
    rw [pgRows, List.length_cons, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h1 := pgRun_le (hf j0) r.1 r.2 NU
    have h2 := pgRows_le hf NU rs (j0 + 1)
    rw [show j0 + 1 + rs.length = j0 + (rs.length + 1) by omega] at h2
    linarith

theorem pg_strip_le (dm : ZDom) (G : PGGrid) (i : ℕ) (rows : List (ℕ × ℕ))
    (hlen : rows.length ≤ G.NY) :
    pgStrip dm G i rows ≤ ∑ j ∈ range G.NY, ∑ k ∈ range G.NU, pgVal dm (G.box i j k) := by
  unfold pgStrip
  refine (pgRows_le (fun j k => pgVal_nonneg dm _) G.NU rows 0).trans ?_
  rw [zero_add, ← Finset.range_eq_Ico]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hlen)
    fun j _ _ => Finset.sum_nonneg fun k _ => pgVal_nonneg dm _

theorem pg_strips_le {dm : ZDom} (hc : 0 < (zdR dm).2.2.1) (G : PGGrid)
    (rows : ℕ → List (ℕ × ℕ)) (hlen : ∀ i, (rows i).length ≤ G.NY) :
    ((∑ i ∈ range G.NX, pgStrip dm G i (rows i) : ℚ) : ℝ) ≤
      ∫ x in pgXr G 0..pgXr G G.NX, ∫ y in pgYr G 0..pgYr G G.NY,
        ∫ u in pgUr G 0..pgUr G G.NU, pgK dm x y u := by
  refine le_trans ?_ (pg_grid_le hc G)
  exact_mod_cast Finset.sum_le_sum fun i _ => pg_strip_le dm G i (rows i) (hlen i)

end Goldbach1745928.V7.Weight
