import Goldbach1745928.V7.Weight.BuchstabRGSound
import Goldbach1745928.V7.Weight.BuchstabPGVal

/-!
# The pointwise cell bound for the root third-level gain (eunha2)
-/

namespace Goldbach1745928.V7.Weight

open Real
open scoped Classical

set_option maxHeartbeats 1600000 in
theorem rg_low_le (br : Bool) (B : ZBox)
    (hok : rgIntOk br B (rgGP B) (rgLB br B) = true) (hg : 0 ≤ gtLo (rgSo B (rgGP B)))
    (hfin : pgFinOk B (rgGP B) (rgLB br B) (rgParams B (rgGP B) (rgLB br B)) = true)
    {x y u : ℝ} (hB : B.In x y u) :
    (rgParams B (rgGP B) (rgLB br B)).toPGL.low x y u ≤ rgKf x y u := by
  set gP := rgGP B
  set lB := rgLB br B
  simp only [rgIntOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨d1, d2, d3, d4, d5, d6, d7, d8, hnum, hq0, hsl, hd1, hgu⟩, hact⟩ := hok
  simp only [pgFinOk, decide_eq_true_eq] at hfin
  obtain ⟨hsoh, hsh, -⟩ := hfin
  have hBin := hB
  obtain ⟨bx0, bx1, by0, by1, bu0, bu1⟩ := hB
  have hM : (pgM : ℝ) = 80000 := by norm_num [pgM]
  rw [hM] at bx0 bx1 by0 by1 bu0 bu1
  have cast : ∀ {p q : ℤ}, p ≤ q → (p : ℝ) ≤ q := fun h => by exact_mod_cast h
  have castl : ∀ {p q : ℤ}, p < q → (p : ℝ) < q := fun h => by exact_mod_cast h
  have e1 := cast d1; have e2 := cast d2; have e3 := cast d3; have e4 := castl d4
  have e5 := cast d5; have e6 := castl d6; have e7 := castl d7
  push_cast at e1 e2 e3 e4 e5 e6 e7
  -- coordinates
  have hu0 : (1 : ℝ) / 500 < u := by linarith
  have huy : u < y := by linarith
  have hyx : y < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have hu : 0 < u := by linarith
  -- pos2
  have hplo := rg_plo_le hBin hx0
  have hS := pgS_eq
  have hSp := pgS_pos
  have e8 := castl d8
  push_cast at e8
  have hpos : x + 3 * y + δRoot < level2 x y := by
    have : (26707200 : ℝ) * (B.x1 + 3 * B.y1) + 1 ≤ rgPlo B := by
      have := Int.add_one_le_of_lt d8; exact_mod_cast this
    rw [hS] at hplo
    have hxy : (26707200 : ℝ) * 80000 * (x + 3 * y) ≤ 26707200 * (B.x1 + 3 * B.y1) := by nlinarith
    unfold δRoot; nlinarith
  have hKf : rgKf x y u = (pU ((level2 x y - x - y - u) / u) -
      pU ((level3 x y u - x - y - u) / u)) / (u * (x * y * u)) := by
    unfold rgKf rootK3
    rw [if_pos ⟨by unfold hRoot; linarith, hyx, by unfold hRoot; linarith, huy⟩, if_pos (show rootPos2 x y from hpos)]
  rw [hKf]
  have hgP := rg_level2_le_gP (B := B) hBin
  have hlB := rg_lB_le_level3 br hBin hact
  -- real values
  set gR := azR gP x y u / pgS with hgR
  set lR := azR lB x y u / pgS with hlR
  have hPg : level2 x y ≤ gR := by rw [hgR, le_div_iff₀ hSp]; linarith
  have hlg : gR ≤ lR := by
    have h1 := mnbZ_le (a := azSub lB gP) hBin
    rw [azR_sub] at h1
    have h2 : (0 : ℝ) ≤ mnbZ (azSub lB gP) B := by exact_mod_cast hnum
    rw [hgR, hlR]; exact div_le_div_of_nonneg_right (by linarith) hSp.le
  have hlC : lR ≤ level3 x y u := by rw [hlR, div_le_iff₀ hSp]; linarith
  have hd0 : (0 : ℝ) < δRoot := by unfold δRoot; norm_num
  set Qs := gR - x - y - u
  set Rs := lR - x - y - u
  have hQs : u < Qs := by simp only [Qs]; linarith [hpos, hPg, huy, hd0]
  have hRs : Qs ≤ Rs := by simp only [Qs, Rs]; linarith
  have eQ : Qs = azR (azSub gP sXYUZ) x y u / pgS := by
    rw [azR_sub, azR_sXYU]; simp only [Qs, hgR]; field_simp; ring
  have eR : Rs = azR (azSub lB sXYUZ) x y u / pgS := by
    rw [azR_sub, azR_sXYU]; simp only [Rs, hlR]; field_simp; ring
  have hD1 : Qs ≤ (mxbZ (azSub gP sXYUZ) B : ℝ) / pgS := by
    rw [eQ]; exact div_le_div_of_nonneg_right (le_mxbZ hBin) hSp.le
  have hD1' : (mnbZ (azSub gP sXYUZ) B : ℝ) / pgS ≤ Qs := by
    rw [eQ]; exact div_le_div_of_nonneg_right (mnbZ_le hBin) hSp.le
  have hD2 : Rs ≤ (mxbZ (azSub lB sXYUZ) B : ℝ) / pgS := by
    rw [eR]; exact div_le_div_of_nonneg_right (le_mxbZ hBin) hSp.le
  have hSL : (mnbZ (azSub lB sXYUZ) B : ℝ) / pgS ≤ Rs := by
    rw [eR]; exact div_le_div_of_nonneg_right (mnbZ_le hBin) hSp.le
  have hslR : (0 : ℝ) < mnbZ (azSub lB sXYUZ) B := by exact_mod_cast hsl
  have hd1R : (0 : ℝ) < mxbZ (azSub gP sXYUZ) B := by exact_mod_cast hd1
  have hsohR : (mxbZ (azSub gP sXYUZ) B : ℝ) / (26707200 * B.u0) ≤ 5 := by
    have := (Rat.cast_le (K := ℝ)).2 hsoh; push_cast at this; exact this
  have hshR : (mxbZ (azSub lB sXYUZ) B : ℝ) / (26707200 * B.u0) ≤ 5 := by
    have := (Rat.cast_le (K := ℝ)).2 hsh; push_cast at this; exact this
  have hu0' : (0 : ℝ) < B.u0 := by linarith
  have hsoU : Qs / u ≤ (mxbZ (azSub gP sXYUZ) B : ℝ) / (26707200 * B.u0) := by
    rw [div_le_div_iff₀ hu (by positivity)]
    have hm : (0 : ℝ) ≤ (mxbZ (azSub gP sXYUZ) B : ℝ) / pgS := div_nonneg hd1R.le hSp.le
    calc _ ≤ (mxbZ (azSub gP sXYUZ) B : ℝ) / pgS * (26707200 * (80000 * u)) :=
          mul_le_mul hD1 (by linarith) (by positivity) hm
      _ = _ := by rw [hS]; ring
  have hshU : Rs / u ≤ (mxbZ (azSub lB sXYUZ) B : ℝ) / (26707200 * B.u0) := by
    rw [div_le_div_iff₀ hu (by positivity)]
    have hm : (0 : ℝ) ≤ (mxbZ (azSub lB sXYUZ) B : ℝ) / pgS :=
      div_nonneg (hslR.le.trans ((mnbZ_le hBin).trans (le_mxbZ hBin))) hSp.le
    calc _ ≤ (mxbZ (azSub lB sXYUZ) B : ℝ) / pgS * (26707200 * (80000 * u)) :=
          mul_le_mul hD2 (by linarith) (by positivity) hm
      _ = _ := by rw [hS]; ring
  -- profile values
  have hso1 : 1 ≤ (level2 x y - x - y - u) / u := by rw [le_div_iff₀ hu]; linarith
  have hso2 : (level2 x y - x - y - u) / u ≤ Qs / u :=
    div_le_div_of_nonneg_right (by simp only [Qs]; linarith) hu.le
  have hsn : Rs / u ≤ (level3 x y u - x - y - u) / u :=
    div_le_div_of_nonneg_right (by simp only [Rs]; linarith) hu.le
  have hQ1 : 1 ≤ Qs / u := hso1.trans hso2
  have hR1 : 1 ≤ Rs / u := hQ1.trans (div_le_div_of_nonneg_right hRs hu.le)
  have hpu : (1 + pgG (Qs / u - 1)) / (Qs / u) ≤ pU ((level2 x y - x - y - u) / u) := by
    rw [← pU_eq_G' hQ1 (hsoU.trans hsohR)]; exact pU_anti hso2
  have hpn : pU ((level3 x y u - x - y - u) / u) ≤ (1 + pgG (Rs / u - 1)) / (Rs / u) := by
    rw [← pU_eq_G' hR1 (hshU.trans hshR)]; exact pU_anti hsn
  have hQs0 : 0 < Qs := by linarith
  have hRs0 : 0 < Rs := by linarith
  refine le_trans ?_ (rg_kf_alg hx0 hy0 hu hQs0 hRs0 hpu hpn)
  set c := rgParams B gP lB with hc
  have hgu' : (gP.2.2.2 : ℝ) = 0 := by exact_mod_cast hgu
  have hN : c.toPGL.N x y u = Rs - Qs := by
    have h1 : Rs - Qs = azR (azSub lB gP) x y u / pgS := by
      rw [azR_sub]; simp only [Rs, Qs, hlR, hgR]; field_simp; ring
    rw [h1, azR_div_S]
    simp only [hc, PGQ.toPGL, PGL.N, rgParams, pgParams]; push_cast; ring
  have hQ : c.toPGL.Q x y / u - 2 = Qs / u - 1 := by
    have h1 : c.toPGL.Q x y = Qs + u := by
      simp only [Qs, hgR]; rw [azR_div_S, hgu']
      simp only [hc, PGQ.toPGL, PGL.Q, rgParams, pgParams]; push_cast; ring
    rw [h1]; field_simp; ring
  have hR : c.toPGL.R x y / u + (c.toPGL.ρ - 1) = Rs / u - 1 := by
    have h1 : c.toPGL.R x y + c.toPGL.ρ * u = Rs := by
      simp only [Rs, hlR]; rw [azR_div_S]
      simp only [hc, PGQ.toPGL, PGL.R, rgParams, pgParams]; push_cast; ring
    rw [← h1]; field_simp; ring
  set mg : ℝ := (mxbZ (azSub gP sXYUZ) B : ℝ)
  set ml : ℝ := (mxbZ (azSub lB sXYUZ) B : ℝ)
  set sl : ℝ := (mnbZ (azSub lB sXYUZ) B : ℝ)
  set K : ℝ := (B.x1 / 80000) * (B.y1 / 80000) * (B.u1 / 80000) *
      (mg / (26707200 * 80000)) * (ml / (26707200 * 80000))
  have hcM0 : ((pgParams B gP lB).cM : ℝ) ≤ 1 / K := by
    have h := (Rat.cast_le (K := ℝ)).2 (rdnB_le (1 / ((B.x1 / 80000 : ℚ) * (B.y1 / 80000) *
      (B.u1 / 80000) * ((mxbZ (azSub gP sXYUZ) B : ℚ) / (26707200 * 80000)) *
      ((mxbZ (azSub lB sXYUZ) B : ℚ) / (26707200 * 80000)))))
    simp only [pgParams, K, mg, ml]
    push_cast at h ⊢; exact h
  have hcN : 1 / (sl / (26707200 * B.u1) * (B.x0 / 80000) * (B.y0 / 80000) *
      (B.u0 / 80000) * (B.u0 / 80000)) ≤ (c.toPGL.cN : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 (le_rupB (1 / ((mnbZ (azSub lB sXYUZ) B : ℚ) /
      (26707200 * B.u1) * (B.x0 / 80000) * (B.y0 / 80000) * (B.u0 / 80000) * (B.u0 / 80000))))
    simp only [hc, PGQ.toPGL, rgParams, pgParams, sl]
    push_cast at h ⊢; exact h
  have hcPN : c.toPGL.cP = c.toPGL.cN := rfl
  have hG1 := pgG_nonneg' (Qs / u - 1)
  have hGm : pgG (Qs / u - 1) ≤ pgG (Rs / u - 1) :=
    pgG_monotone (by have := div_le_div_of_nonneg_right hRs hu.le; linarith)
  -- G lower bound at the cell's smallest `s_old`
  have hSv : pgS = 26707200 * 80000 := by rw [hS]; norm_num
  have hU1 : (0 : ℝ) < B.u1 := by linarith
  have hso_lo : ((rgSo B gP : ℚ) : ℝ) ≤ Qs / u - 1 := by
    have e : ((rgSo B gP : ℚ) : ℝ) = (mnbZ (azSub gP sXYUZ) B : ℝ) / (26707200 * B.u1) - 1 := by
      simp only [rgSo]; push_cast; ring
    rw [e]
    have hmg0 : (mnbZ (azSub gP sXYUZ) B : ℝ) / pgS ≤ Qs := hD1'
    rw [hSv] at hmg0
    have key : (mnbZ (azSub gP sXYUZ) B : ℝ) / (26707200 * B.u1) ≤ Qs / u := by
      rw [div_le_div_iff₀ (by positivity) hu]
      have hq0 : 0 ≤ Qs := hQs0.le
      have h80 : 80000 * u ≤ B.u1 := by linarith
      have hm2 : (mnbZ (azSub gP sXYUZ) B : ℝ) ≤ Qs * (26707200 * 80000) := by
        rwa [div_le_iff₀ (by norm_num)] at hmg0
      nlinarith
    linarith
  have hso4 : ((rgSo B gP : ℚ) : ℝ) ≤ 4 := by
    have := hsoU.trans hsohR; linarith
  have hgG : ((gtLo (rgSo B gP) : ℚ) : ℝ) ≤ pgG (Qs / u - 1) :=
    (gtLo_le (by exact_mod_cast hso4)).trans (pgG_monotone hso_lo)
  have hg0 : (0 : ℝ) ≤ ((gtLo (rgSo B gP) : ℚ) : ℝ) := by exact_mod_cast hg
  have hx1 : x ≤ B.x1 / 80000 := by linarith only [bx1]
  have hy1 : y ≤ B.y1 / 80000 := by linarith only [by1]
  have hu1' : u ≤ B.u1 / 80000 := by linarith only [bu1]
  have hx0' : (B.x0 : ℝ) / 80000 ≤ x := by linarith only [bx0]
  have hy0' : (B.y0 : ℝ) / 80000 ≤ y := by linarith only [by0]
  have hu0'' : (B.u0 : ℝ) / 80000 ≤ u := by linarith only [bu0]
  rw [hSv] at hD1 hD2 hSL
  have hX0 : (0 : ℝ) < B.x0 := by linarith
  have hY0 : (0 : ℝ) < B.y0 := by linarith
  -- term 1
  have hK : x * y * u * Qs * Rs ≤ K :=
    prod5_le hx0.le hy0.le hu.le hQs0.le hRs0.le hx1 hy1 hu1' hD1 hD2
  have hK0 : 0 < x * y * u * Qs * Rs := pos5 hx0 hy0 hu hQs0 hRs0
  have t1 : c.toPGL.cM * (Rs - Qs) ≤ (Rs - Qs) * (1 + pgG (Qs / u - 1)) / (x * y * u * Qs * Rs) := by
    have hcm : (c.toPGL.cM : ℝ) ≤ 1 / K * (1 + pgG (Qs / u - 1)) := by
      have h := (Rat.cast_le (K := ℝ)).2 (rdnB_le ((pgParams B gP lB).cM * (1 + gtLo (rgSo B gP))))
      have e : (c.toPGL.cM : ℝ) = ((rdnB ((pgParams B gP lB).cM * (1 + gtLo (rgSo B gP))) : ℚ) : ℝ) :=
        rfl
      rw [e]
      refine h.trans ?_
      push_cast
      have hK0' : 0 ≤ 1 / K := by
        have : 0 < K := lt_of_lt_of_le hK0 hK
        positivity
      calc ((pgParams B gP lB).cM : ℝ) * (1 + (gtLo (rgSo B gP) : ℝ))
          ≤ 1 / K * (1 + (gtLo (rgSo B gP) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcM0 (by linarith)
        _ ≤ 1 / K * (1 + pgG (Qs / u - 1)) := mul_le_mul_of_nonneg_left (by linarith) hK0'
    calc c.toPGL.cM * (Rs - Qs) ≤ 1 / K * (1 + pgG (Qs / u - 1)) * (Rs - Qs) :=
          mul_le_mul_of_nonneg_right hcm (by linarith only [hRs])
      _ ≤ 1 / (x * y * u * Qs * Rs) * (1 + pgG (Qs / u - 1)) * (Rs - Qs) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith only [hRs])
          exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hK0 hK) (by linarith)
      _ = _ := by ring
  -- terms 2 + 3
  have t23 : c.toPGL.cN * (pgG (Qs / u - 1) - pgG (Rs / u - 1)) ≤
      (pgG (Qs / u - 1) - pgG (Rs / u - 1)) / (Rs / u * x * y * u * u) := by
    have hsU : sl / (26707200 * B.u1) ≤ Rs / u := by
      rw [div_le_div_iff₀ (by positivity) hu]
      calc sl * u ≤ (sl / (26707200 * 80000)) * 80000 * 26707200 * u := by
            apply le_of_eq; field_simp
        _ ≤ Rs * (26707200 * B.u1) := by
            have h0 : 0 ≤ sl / (26707200 * 80000) := div_nonneg hslR.le (by norm_num)
            have := mul_le_mul hSL (show 80000 * u ≤ B.u1 by linarith only [bu1]) (by linarith only [hu])
              (by linarith only [hRs0])
            nlinarith only [this, h0]
    have hK0 : 0 < sl / (26707200 * B.u1) * (B.x0 / 80000) * (B.y0 / 80000) * (B.u0 / 80000) *
        (B.u0 / 80000) := pos5 (div_pos hslR (by positivity)) (by positivity) (by positivity)
          (by positivity) (by positivity)
    have hK : sl / (26707200 * B.u1) * (B.x0 / 80000) * (B.y0 / 80000) * (B.u0 / 80000) *
        (B.u0 / 80000) ≤ Rs / u * x * y * u * u :=
      prod5_le (div_pos hslR (by positivity)).le (by positivity) (by positivity) (by positivity)
        (by positivity) hsU hx0' hy0' hu0'' hu0''
    have hneg : pgG (Qs / u - 1) - pgG (Rs / u - 1) ≤ 0 := by linarith
    calc c.toPGL.cN * (pgG (Qs / u - 1) - pgG (Rs / u - 1))
        ≤ 1 / (sl / (26707200 * B.u1) * (B.x0 / 80000) * (B.y0 / 80000) * (B.u0 / 80000) *
          (B.u0 / 80000)) * (pgG (Qs / u - 1) - pgG (Rs / u - 1)) :=
          mul_le_mul_of_nonpos_right hcN hneg
      _ ≤ 1 / (Rs / u * x * y * u * u) * (pgG (Qs / u - 1) - pgG (Rs / u - 1)) :=
          mul_le_mul_of_nonpos_right (one_div_le_one_div_of_le hK0 hK) hneg
      _ = _ := by ring
  unfold PGL.low
  rw [hN, hQ, hR, hcPN]
  linarith only [t1, t23]

end Goldbach1745928.V7.Weight
