import Goldbach1745928.V7.Weight.BuchstabPGInt
import Goldbach1745928.V7.Weight.BuchstabPGVal

/-!
# One cell: `u`-integration and the rational value (eunha2, pair gain)
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set

/-- The real cell parameters. -/
noncomputable def pgC (B : ZBox) : PGL := (pgParams B (pgGP B) (pgLB B)).toPGL

/-- The pair-gain integrand of a domain code. -/
noncomputable def pgK (dm : ZDom) : ℝ → ℝ → ℝ → ℝ :=
  pgKf (zdR dm).1 (zdR dm).2.1 (zdR dm).2.2.1 (zdR dm).2.2.2

theorem pgOk_parts {dm : ZDom} {B : ZBox} (h : pgOk dm B = true) :
    pgIntOk dm B (pgGP B) (pgLB B) = true ∧
      pgFinOk B (pgGP B) (pgLB B) (pgParams B (pgGP B) (pgLB B)) = true ∧
      pgExtraOk B (pgGP B) (pgParams B (pgGP B) (pgLB B)) = true := by
  simp only [pgOk, Bool.and_eq_true] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem pgQ0_eval (a : AZ) (x y u : ℝ) :
    azR (pgQ0 a) x y u / pgS = (a.1 : ℝ) / (26707200 * 80000) + ((a.2.1 : ℝ) / 26707200 - 1) * x +
      ((a.2.2.1 : ℝ) / 26707200 - 1) * y := by
  rw [azR_div_S]; simp only [pgQ0]; push_cast; ring

theorem pg_cell_u {dm : ZDom} {B : ZBox} (hok : pgOk dm B = true) {x y : ℝ}
    (hx0 : (B.x0 : ℝ) < pgM * x) (hx1 : pgM * x < B.x1) (hy0 : (B.y0 : ℝ) < pgM * y)
    (hy1 : pgM * y < B.y1) (hint : IntervalIntegrable (pgK dm x y) volume
      ((B.u0 : ℝ) / 80000) ((B.u1 : ℝ) / 80000)) :
    ((B.u1 : ℝ) / 80000 - B.u0 / 80000) * (pgC B).phi (B.u0 / 80000) (B.u1 / 80000) x y ≤
      ∫ u in (B.u0 : ℝ) / 80000..B.u1 / 80000, pgK dm x y u := by
  obtain ⟨hI, hF, hE⟩ := pgOk_parts hok
  have hI' := hI
  simp only [pgIntOk, Bool.and_eq_true, decide_eq_true_eq] at hI'
  obtain ⟨⟨-, -, -, -, -, d6, d7, -, -, -, -, -, -, -, hRl, -, -, -⟩, -⟩ := hI'
  have hE' := hE
  simp only [pgExtraOk, decide_eq_true_eq] at hE'
  obtain ⟨hQg, hcP, hcN, -⟩ := hE'
  have hM : (pgM : ℝ) = 80000 := by norm_num [pgM]
  have e6 : (160 : ℝ) ≤ B.u0 := by exact_mod_cast d6
  have e7 : (B.u0 : ℝ) < B.u1 := by exact_mod_cast d7
  have hu0 : (0 : ℝ) < B.u0 / 80000 := by positivity
  have h01 : (B.u0 : ℝ) / 80000 < B.u1 / 80000 := by linarith
  have hCl : B.Cl x y (B.u0 / 80000) := ⟨hx0.le, hx1.le, hy0.le, hy1.le,
    by rw [hM]; linarith, by rw [hM]; linarith⟩
  have hS := pgS_pos
  have hQ : 0 ≤ (pgC B).Q x y := by
    have h1 := mnbZ_le_cl (a := pgQ0 (pgGP B)) hCl
    have h2 : (0 : ℝ) ≤ mnbZ (pgQ0 (pgGP B)) B := by exact_mod_cast hQg
    have h3 : 0 ≤ azR (pgQ0 (pgGP B)) x y (B.u0 / 80000) / pgS := div_nonneg (by linarith) hS.le
    rw [pgQ0_eval] at h3
    simp only [pgC, PGL.Q, PGQ.toPGL, pgParams]; push_cast; linarith
  have hR : 0 ≤ (pgC B).R x y := by
    have h1 := mnbZ_le_cl (a := pgQ0 (pgLB B)) hCl
    have h2 : (0 : ℝ) ≤ mnbZ (pgQ0 (pgLB B)) B := by exact_mod_cast hRl
    have h3 : 0 ≤ azR (pgQ0 (pgLB B)) x y (B.u0 / 80000) / pgS := div_nonneg (by linarith) hS.le
    rw [pgQ0_eval] at h3
    simp only [pgC, PGL.R, PGQ.toPGL, pgParams]; push_cast; linarith
  have hcP' : (0 : ℝ) ≤ (pgC B).cP := by simp only [pgC, PGQ.toPGL]; exact_mod_cast hcP
  have hcN' : (0 : ℝ) ≤ (pgC B).cN := by simp only [pgC, PGQ.toPGL]; exact_mod_cast hcN
  refine (pgC B).int_u hu0 h01 hQ hR hcP' hcN' hint fun u hu => ?_
  exact pg_low_le dm B hI hF ⟨hx0, hx1, hy0, hy1, by rw [hM]; linarith [hu.1],
    by rw [hM]; linarith [hu.2]⟩

theorem rdn12_le (q : ℚ) : rdn12 q ≤ q := by
  unfold rdn12; rw [div_le_iff₀ (by norm_num)]; exact Int.floor_le _

/-- The cell is used. -/
def pgP (dm : ZDom) (B : ZBox) : Prop := pgOk dm B = true ∧ 0 < pgRaw B

/-- Real cell volume. -/
noncomputable def pgVol (B : ZBox) : ℝ :=
  ((B.x1 : ℝ) / 80000 - B.x0 / 80000) * ((B.y1 : ℝ) / 80000 - B.y0 / 80000) *
    ((B.u1 : ℝ) / 80000 - B.u0 / 80000)

open scoped Classical in
theorem pgVal_le (dm : ZDom) (B : ZBox) :
    (pgVal dm B : ℝ) ≤ if pgP dm B then pgVol B * (pgC B).val (B.u0 / 80000) (B.u1 / 80000)
      (B.y0 / 80000) (B.y1 / 80000) (B.x0 / 80000) (B.x1 / 80000) else 0 := by
  unfold pgVal pgPick
  by_cases hP : pgP dm B
  · obtain ⟨hok, hr⟩ := hP
    rw [if_pos (by simp [hok, hr]), if_pos ⟨hok, hr⟩]
    obtain ⟨hI, -, hE⟩ := pgOk_parts hok
    have hI' := hI
    simp only [pgIntOk, Bool.and_eq_true, decide_eq_true_eq] at hI'
    obtain ⟨⟨-, -, -, -, -, -, d7, -, -, d10, d11, -⟩, -⟩ := hI'
    simp only [pgExtraOk, decide_eq_true_eq] at hE
    obtain ⟨-, hcP, hcN, hq, t1, t2, t3, t4, t5, t6, t7, t8⟩ := hE
    have hv := valq_le_val _ _ _ _ _ _ _ hcP hcN hq t1 t2 t3 t4 t5 t6 t7 t8
    have hrd : pgRaw B ≤ (B.x1 - B.x0) * (B.y1 - B.y0) * (B.u1 - B.u0) / 80000 ^ 3 *
        (pgParams B (pgGP B) (pgLB B)).valq (B.u0 / 80000) (B.u1 / 80000) (B.y0 / 80000)
          (B.y1 / 80000) (B.x0 / 80000) (B.x1 / 80000) := by
      unfold pgRaw
      have := rdn12_le ((B.x1 - B.x0) * (B.y1 - B.y0) * (B.u1 - B.u0) / 80000 ^ 3 *
        (pgParams B (pgGP B) (pgLB B)).valq (B.u0 / 80000) (B.u1 / 80000) (B.y0 / 80000)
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
    unfold pgC
    rw [ev]
    linarith
  · rw [if_neg hP]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact absurd h hP
    · simp

end Goldbach1745928.V7.Weight
