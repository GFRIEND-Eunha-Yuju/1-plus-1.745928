import Goldbach1745928.V7.Weight.BuchstabRGLow
import Goldbach1745928.V7.Weight.BuchstabPGCellInt

/-!
# One root-gain cell: `u`-integration and the rational value (eunha2)
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set

/-- The real cell parameters of branch `br`. -/
noncomputable def rgC (br : Bool) (B : ZBox) : PGL := (rgParams B (rgGP B) (rgLB br B)).toPGL

theorem rgOk_parts {br : Bool} {B : ZBox} (h : rgOk br B = true) :
    rgIntOk br B (rgGP B) (rgLB br B) = true ∧ 0 ≤ gtLo (rgSo B (rgGP B)) ∧
      pgFinOk B (rgGP B) (rgLB br B) (rgParams B (rgGP B) (rgLB br B)) = true ∧
      pgExtraOk B (rgGP B) (rgParams B (rgGP B) (rgLB br B)) = true := by
  simp only [rgOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem rgOk_box {br : Bool} {B : ZBox} (h : rgOk br B = true) :
    160 ≤ B.u0 ∧ B.u0 < B.u1 ∧ B.y0 < B.y1 ∧ B.x0 < B.x1 := by
  have h1 := (rgOk_parts h).1
  simp only [rgIntOk, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨-, -, d3, d4, -, d6, d7, -⟩, -⟩ := h1
  exact ⟨d3, d4, d6, d7⟩

theorem rg_cell_u {br : Bool} {B : ZBox} (hok : rgOk br B = true) {x y : ℝ}
    (hx0 : (B.x0 : ℝ) < pgM * x) (hx1 : pgM * x < B.x1) (hy0 : (B.y0 : ℝ) < pgM * y)
    (hy1 : pgM * y < B.y1) (hint : IntervalIntegrable (rgKf x y) volume
      ((B.u0 : ℝ) / 80000) ((B.u1 : ℝ) / 80000)) :
    ((B.u1 : ℝ) / 80000 - B.u0 / 80000) * (rgC br B).phi (B.u0 / 80000) (B.u1 / 80000) x y ≤
      ∫ u in (B.u0 : ℝ) / 80000..B.u1 / 80000, rgKf x y u := by
  obtain ⟨hI, hg, hF, hE⟩ := rgOk_parts hok
  have hI' := hI
  simp only [rgIntOk, Bool.and_eq_true, decide_eq_true_eq] at hI'
  obtain ⟨⟨-, -, d3, d4, -, -, -, -, -, hRl, -, -, -⟩, -⟩ := hI'
  have hE' := hE
  simp only [pgExtraOk, decide_eq_true_eq] at hE'
  obtain ⟨hQg, hcP, hcN, -⟩ := hE'
  have hM : (pgM : ℝ) = 80000 := by norm_num [pgM]
  have e6 : (160 : ℝ) ≤ B.u0 := by exact_mod_cast d3
  have e7 : (B.u0 : ℝ) < B.u1 := by exact_mod_cast d4
  have hu0 : (0 : ℝ) < B.u0 / 80000 := by positivity
  have h01 : (B.u0 : ℝ) / 80000 < B.u1 / 80000 := by linarith
  have hCl : B.Cl x y (B.u0 / 80000) := ⟨hx0.le, hx1.le, hy0.le, hy1.le,
    by rw [hM]; linarith, by rw [hM]; linarith⟩
  have hS := pgS_pos
  have hQ : 0 ≤ (rgC br B).Q x y := by
    have h1 := mnbZ_le_cl (a := pgQ0 (rgGP B)) hCl
    have h2 : (0 : ℝ) ≤ mnbZ (pgQ0 (rgGP B)) B := by exact_mod_cast hQg
    have h3 : 0 ≤ azR (pgQ0 (rgGP B)) x y (B.u0 / 80000) / pgS := div_nonneg (by linarith) hS.le
    rw [pgQ0_eval] at h3
    simp only [rgC, PGL.Q, PGQ.toPGL, rgParams, pgParams]; push_cast; linarith
  have hR : 0 ≤ (rgC br B).R x y := by
    have h1 := mnbZ_le_cl (a := pgQ0 (rgLB br B)) hCl
    have h2 : (0 : ℝ) ≤ mnbZ (pgQ0 (rgLB br B)) B := by exact_mod_cast hRl
    have h3 : 0 ≤ azR (pgQ0 (rgLB br B)) x y (B.u0 / 80000) / pgS := div_nonneg (by linarith) hS.le
    rw [pgQ0_eval] at h3
    simp only [rgC, PGL.R, PGQ.toPGL, rgParams, pgParams]; push_cast; linarith
  have hcP' : (0 : ℝ) ≤ (rgC br B).cP := by simp only [rgC, PGQ.toPGL]; exact_mod_cast hcP
  have hcN' : (0 : ℝ) ≤ (rgC br B).cN := by simp only [rgC, PGQ.toPGL]; exact_mod_cast hcN
  refine (rgC br B).int_u hu0 h01 hQ hR hcP' hcN' hint fun u hu => ?_
  exact rg_low_le br B hI hg hF ⟨hx0, hx1, hy0, hy1, by rw [hM]; linarith [hu.1],
    by rw [hM]; linarith [hu.2]⟩

/-- The cell is used (branch `br`). -/
def rgP (br : Bool) (B : ZBox) : Prop := rgOk br B = true ∧ 0 < rgRaw br B

theorem rgC_c_nonneg {br : Bool} {B : ZBox} (h : rgOk br B = true) :
    0 ≤ (rgC br B).cP ∧ 0 ≤ (rgC br B).cN := by
  have hE := (rgOk_parts h).2.2.2
  simp only [pgExtraOk, decide_eq_true_eq] at hE
  obtain ⟨-, hcP, hcN, -⟩ := hE
  exact ⟨by simp only [rgC, PGQ.toPGL]; exact_mod_cast hcP,
    by simp only [rgC, PGQ.toPGL]; exact_mod_cast hcN⟩

open scoped Classical in
theorem rgVal1_le (br : Bool) (B : ZBox) :
    (rgVal1 br B : ℝ) ≤ if rgP br B then pgVol B * (rgC br B).val (B.u0 / 80000) (B.u1 / 80000)
      (B.y0 / 80000) (B.y1 / 80000) (B.x0 / 80000) (B.x1 / 80000) else 0 := by
  unfold rgVal1 pgPick
  by_cases hP : rgP br B
  · obtain ⟨hok, hr⟩ := hP
    rw [if_pos (by simp [hok, hr]), if_pos ⟨hok, hr⟩]
    obtain ⟨-, -, -, hE⟩ := rgOk_parts hok
    obtain ⟨-, d7, d10, d11⟩ := rgOk_box hok
    simp only [pgExtraOk, decide_eq_true_eq] at hE
    obtain ⟨-, hcP, hcN, hq, t1, t2, t3, t4, t5, t6, t7, t8⟩ := hE
    have hv := valq_le_val _ _ _ _ _ _ _ hcP hcN hq t1 t2 t3 t4 t5 t6 t7 t8
    have hrd : rgRaw br B ≤ (B.x1 - B.x0) * (B.y1 - B.y0) * (B.u1 - B.u0) / 80000 ^ 3 *
        (rgParams B (rgGP B) (rgLB br B)).valq (B.u0 / 80000) (B.u1 / 80000) (B.y0 / 80000)
          (B.y1 / 80000) (B.x0 / 80000) (B.x1 / 80000) := by
      unfold rgRaw
      have := rdn12_le ((B.x1 - B.x0) * (B.y1 - B.y0) * (B.u1 - B.u0) / 80000 ^ 3 *
        (rgParams B (rgGP B) (rgLB br B)).valq (B.u0 / 80000) (B.u1 / 80000) (B.y0 / 80000)
          (B.y1 / 80000) (B.x0 / 80000) (B.x1 / 80000) * 10 ^ 6)
      rw [div_le_iff₀ (by norm_num)]; exact this
    have hrdR := (Rat.cast_le (K := ℝ)).2 hrd
    have e7 : (B.u0 : ℝ) < B.u1 := by exact_mod_cast d7
    have e10 : (B.y0 : ℝ) < B.y1 := by exact_mod_cast d10
    have e11 : (B.x0 : ℝ) < B.x1 := by exact_mod_cast d11
    have hvol : 0 ≤ pgVol B := by
      unfold pgVol
      have : (0:ℝ) ≤ (B.x1 : ℝ) / 80000 - B.x0 / 80000 := by linarith
      have : (0:ℝ) ≤ (B.y1 : ℝ) / 80000 - B.y0 / 80000 := by linarith
      have : (0:ℝ) ≤ (B.u1 : ℝ) / 80000 - B.u0 / 80000 := by linarith
      positivity
    push_cast at hrdR hv
    have hm := mul_le_mul_of_nonneg_left hv hvol
    have ev : pgVol B = ((B.x1 : ℝ) - B.x0) * (B.y1 - B.y0) * (B.u1 - B.u0) / 80000 ^ 3 := by
      unfold pgVol; ring
    rw [ev] at hm
    unfold rgC
    rw [ev]
    linarith
  · rw [if_neg hP]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact absurd h hP
    · simp

theorem rgVal1_nonneg (br : Bool) (B : ZBox) : 0 ≤ rgVal1 br B := by
  unfold rgVal1 pgPick
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2.le
  · exact le_rfl

end Goldbach1745928.V7.Weight
