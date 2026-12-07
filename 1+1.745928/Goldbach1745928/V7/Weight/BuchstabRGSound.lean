import Goldbach1745928.V7.Weight.BuchstabRGCell
import Goldbach1745928.V7.Weight.BuchstabPGSound
import Goldbach1745928.V7.Weight.BuchstabRootDefs

/-!
# Soundness of the root third-level gain cell bound (eunha2)

`rgKf x y u` is the integrand `rootK3` of `rootG3` on `h ≤ u < y < x`, `h ≤ y` (else `0`).
On an open cell passing `rgIntOk`/`pgFinOk`: `(rgParams …).toPGL.low ≤ rgKf`.
-/

namespace Goldbach1745928.V7.Weight

open Real
open scoped Classical

/-- The third-level gain integrand of the root tree, extended by `0`. -/
noncomputable def rgKf (x y u : ℝ) : ℝ :=
  if hRoot ≤ y ∧ y < x ∧ hRoot ≤ u ∧ u < y then rootK3 x y u else 0

/-! ## Caps `level2`, `level3` in scaled affine form -/

theorem capW_gen (x y z : ℝ) (A0 A1 A2 : AZ) (u : ℝ)
    (e0 : azR A0 x y u = pgS * ((66 - 34 * z) / 107))
    (e1 : azR A1 x y u = pgS * (153 / 256 - 3 * z / 8))
    (e2 : azR A2 x y u = pgS * (1 - 2 * y)) (x' : ℝ) (hx : x' = x) :
    pgS * capW x' y z =
      psi (min (min (azR A0 x y u) (azR A1 x y u)) (azR A2 x y u)) (azR halfXZ x y u) := by
  subst hx
  unfold capW
  have hS : 0 < pgS := pgS_pos
  rw [psi_mul_pos hS, halfXZ_eq, mul_min_of_nonneg _ _ hS.le, mul_min_of_nonneg _ _ hS.le,
    e0, e1, e2]

theorem capW_XXX (x y u : ℝ) : pgS * capW x x x =
    psi (min (min (azR (1317888000000, -8486400, 0, 0) x y u)
      (azR (1276938000000, -10015200, 0, 0) x y u)) (azR (2136576000000, -53414400, 0, 0) x y u))
      (azR halfXZ x y u) := by
  have hS := pgS_eq
  have h := capW_gen (y := x) (z := x) (x := x) (u := u) (1317888000000, -8486400, 0, 0)
    (1276938000000, -10015200, 0, 0) (2136576000000, -53414400, 0, 0)
    (by rw [hS]; simp only [azR, pgM]; push_cast; ring)
    (by rw [hS]; simp only [azR, pgM]; push_cast; ring)
    (by rw [hS]; simp only [azR, pgM]; push_cast; ring) x rfl
  rw [h]
  simp only [azR, halfXZ]; push_cast; ring_nf

theorem capW_XYY (x y u : ℝ) : pgS * capW x y y =
    psi (min (min (azR (1317888000000, 0, -8486400, 0) x y u)
      (azR (1276938000000, 0, -10015200, 0) x y u)) (azR (2136576000000, 0, -53414400, 0) x y u))
      (azR halfXZ x y u) := by
  have hS := pgS_eq
  exact capW_gen (y := y) (z := y) (x := x) (u := u) _ _ _
    (by rw [hS]; simp only [azR, pgM]; push_cast; ring)
    (by rw [hS]; simp only [azR, pgM]; push_cast; ring)
    (by rw [hS]; simp only [azR, pgM]; push_cast; ring) x rfl

theorem rg_plo_le {B : ZBox} {x y u : ℝ} (hB : B.In x y u) (hx0 : 0 < x) :
    (rgPlo B : ℝ) ≤ pgS * level2 x y := by
  have h1 := pg_lo_capV1 (p := 1) (q := 0) (r := 0) (t := x) hB (by push_cast; ring)
  have h2 := pg_lo_capV1 (p := 0) (q := 1) (r := 0) (t := y) hB (by push_cast; ring)
  have h3 := pg_lo_capV1 (p := 1) (q := 1) (r := 0) (t := x + y) hB (by push_cast; ring)
  have hS := pgS_pos
  have h4 := pg_lo_capW hB (by linarith)
    (mul_nonneg hS.le (capW_nonneg' (y := x) (z := x) (by linarith))) (capW_XXX x y u)
  have h5 := pg_lo_capW hB (by linarith)
    (mul_nonneg hS.le (capW_nonneg' (y := y) (z := y) (by linarith))) (capW_XYY x y u)
  unfold rgPlo
  push_cast
  simp only [wXXXZ, wXYYZ]
  have k : ∀ τ : ℝ, τ ≤ level2 x y → pgS * τ ≤ pgS * level2 x y :=
    fun τ h => mul_le_mul_of_nonneg_left h hS.le
  have t1 : capV1 x ≤ level2 x y := by
    unfold level2 level1; simp only [le_max_iff, le_refl, true_or]
  have t2 : capV1 y ≤ level2 x y := by
    unfold level2; simp only [le_max_iff, le_refl, true_or, or_true]
  have t3 : capV1 (x + y) ≤ level2 x y := by
    unfold level2; simp only [le_max_iff, le_refl, true_or, or_true]
  have t4 : capW x x x ≤ level2 x y := by
    unfold level2 level1; simp only [le_max_iff, le_refl, true_or, or_true]
  have t5 : capW x y y ≤ level2 x y := by
    unfold level2; simp only [le_max_iff, le_refl, or_true]
  exact max_le (max_le (h1.trans (k _ t1)) (h2.trans (k _ t2)))
    (max_le (h3.trans (k _ t3)) (max_le (h4.trans (k _ t4)) (h5.trans (k _ t5))))

theorem rgGP_ge {B : ZBox} {x y u : ℝ} (h : B.Cl x y u) :
    ∀ g ∈ rgGL B, azR g x y u ≤ azR (rgGP B) x y u := by
  intro g hg
  unfold rgGP
  simp only
  set g0 := azSub 0 (argminZ (B.x0 + B.x1) (B.y0 + B.y1) (B.u0 + B.u1) (azSub 0 halfZ)
    ((rgGL B).map fun g => azSub 0 g))
  set k := lmaxZ (fun g => mxbZ (azSub g g0) B) 0 (rgGL B)
  have h1 := le_mxbZ_cl (a := azSub g g0) h
  rw [azR_sub] at h1
  have h2 : (mxbZ (azSub g g0) B : ℝ) ≤ k := by exact_mod_cast lmaxZ_ge' _ _ 0 hg
  have e : azR (g0.1 + k, g0.2) x y u = azR g0 x y u + k := by simp only [azR]; push_cast; ring
  rw [e]; linarith

theorem rgLB_le (br : Bool) {B : ZBox} {x y u : ℝ} (h : B.Cl x y u) :
    ∀ a ∈ rgA br, azR (rgLB br B) x y u ≤ azR a x y u := by
  intro a ha
  unfold rgLB
  simp only
  set a0 := amB B (rgA br)
  set k := lmaxZ (fun a => -mnbZ (azSub a a0) B) 0 (rgA br)
  have h1 := mnbZ_le_cl (a := azSub a a0) h
  rw [azR_sub] at h1
  have h2 : (-mnbZ (azSub a a0) B : ℝ) ≤ k := by exact_mod_cast lmaxZ_ge' _ _ 0 ha
  have e : azR (a0.1 - k, a0.2) x y u = azR a0 x y u - k := by simp only [azR]; push_cast; ring
  rw [e]; linarith

theorem rg_level2_le_gP {B : ZBox} {x y u : ℝ} (hB : B.In x y u) :
    pgS * level2 x y ≤ azR (rgGP B) x y u := by
  have hG := rgGP_ge hB.cl
  have hv : ∀ {p q r : ℤ} {t : ℝ}, t = p * x + q * y + r * u → amB B (vpZ p q r) ∈ rgGL B →
      pgS * capV1 t ≤ azR (rgGP B) x y u := fun ht hm =>
    (capV1_le_vpZ ht _ (amB_mem B (by simp [vpZ]))).trans (hG _ hm)
  have hw : ∀ {A0 A1 A2 : AZ} {τ : ℝ},
      τ = psi (min (min (azR A0 x y u) (azR A1 x y u)) (azR A2 x y u)) (azR halfXZ x y u) →
      amB B [A0, A1, A2] ∈ rgGL B → τ ≤ azR (rgGP B) x y u := fun e hm => by
    rcases psiTermZ_le e _ (amB_mem B (by simp)) with h | h
    · refine h.trans ?_
      rw [← azR_halfZ x y u]; exact hG _ (by simp [rgGL])
    · exact h.trans (hG _ hm)
  unfold level2 level1
  repeat rw [mul_max_of_nonneg _ _ pgS_pos.le]
  refine max_le (max_le (max_le ?_ ?_) ?_) (max_le ?_ ?_)
  · exact hv (p := 1) (q := 0) (r := 0) (by push_cast; ring) (by simp [rgGL])
  · exact hw (capW_XXX x y u) (by simp [rgGL, wXXXZ])
  · exact hv (p := 0) (q := 1) (r := 0) (by push_cast; ring) (by simp [rgGL])
  · exact hv (p := 1) (q := 1) (r := 0) (by push_cast; ring) (by simp [rgGL])
  · exact hw (capW_XYY x y u) (by simp [rgGL, wXYYZ])

theorem azR_act13 (x y u : ℝ) :
    azR (0, 26707200, 53414400, 26707200) x y u = pgS * (x + 2 * y + u) := by
  rw [pgS_eq]; simp only [azR, pgM]; push_cast; ring

/-- The branch cap is below `level3`. -/
theorem rg_lB_le_level3 (br : Bool) {B : ZBox} {x y u : ℝ} (hB : B.In x y u)
    (hact : ∀ a ∈ rgA br, 0 < mnbZ (azSub a (rgAct br)) B) :
    azR (rgLB br B) x y u ≤ pgS * level3 x y u := by
  have hS := pgS_pos
  cases br with
  | true =>
    have hA : ∀ a ∈ vpZ 0 1 1, pgS * (2 * x + y + u) < azR a x y u := fun a ha => by
      have h1 := mnbZ_le (a := azSub a act23Z) hB
      rw [azR_sub, azR_act23] at h1
      have h2 : (0 : ℝ) < mnbZ (azSub a act23Z) B := by exact_mod_cast hact a (by simpa [rgA] using ha)
      linarith
    have e := capV1_vpZ (p := 0) (q := 1) (r := 1) (x := x) (y := y) (u := u) (t := y + u)
      (by push_cast; ring)
    have hv : 2 * x + y + u < capV1 (y + u) := by
      have : pgS * (2 * x + y + u) < pgS * capV1 (y + u) := by
        rw [e]; exact lt_min (lt_min (hA _ (by simp [vpZ])) (hA _ (by simp [vpZ])))
          (hA _ (by simp [vpZ]))
      exact lt_of_mul_lt_mul_left this hS.le
    have hl : azR (rgLB true B) x y u ≤ pgS * capV1 (y + u) :=
      le_capV1_vpZ (p := 0) (q := 1) (r := 1) (by push_cast; ring)
        fun a ha => rgLB_le true hB.cl a (by simpa [rgA] using ha)
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ hS.le)
    unfold level3
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    unfold psiLt; rw [if_pos hv]
  | false =>
    have hA : ∀ a ∈ vpZ 1 0 1, pgS * (x + 2 * y + u) < azR a x y u := fun a ha => by
      have h1 := mnbZ_le (a := azSub a (0, 26707200, 53414400, 26707200)) hB
      rw [azR_sub, azR_act13] at h1
      have h2 : (0 : ℝ) < mnbZ (azSub a (0, 26707200, 53414400, 26707200)) B := by
        exact_mod_cast hact a (by simpa [rgA] using ha)
      linarith
    have e := capV1_vpZ (p := 1) (q := 0) (r := 1) (x := x) (y := y) (u := u) (t := x + u)
      (by push_cast; ring)
    have hv : x + 2 * y + u < capV1 (x + u) := by
      have : pgS * (x + 2 * y + u) < pgS * capV1 (x + u) := by
        rw [e]; exact lt_min (lt_min (hA _ (by simp [vpZ])) (hA _ (by simp [vpZ])))
          (hA _ (by simp [vpZ]))
      exact lt_of_mul_lt_mul_left this hS.le
    have hl : azR (rgLB false B) x y u ≤ pgS * capV1 (x + u) :=
      le_capV1_vpZ (p := 1) (q := 0) (r := 1) (by push_cast; ring)
        fun a ha => rgLB_le false hB.cl a (by simpa [rgA] using ha)
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ hS.le)
    unfold level3
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    unfold psiLt; rw [if_pos hv]

theorem rg_kf_alg {x y u Qs Rs G1 G2 pu pn : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (hQ : 0 < Qs) (hR : 0 < Rs) (hpu : (1 + G1) / (Qs / u) ≤ pu) (hpn : pn ≤ (1 + G2) / (Rs / u)) :
    (Rs - Qs) * (1 + G1) / (x * y * u * Qs * Rs) + (G1 - G2) / (Rs / u * x * y * u * u) ≤
      (pu - pn) / (u * (x * y * u)) := by
  have hd : 0 < u * (x * y * u) := by positivity
  have e : (Rs - Qs) * (1 + G1) / (x * y * u * Qs * Rs) + (G1 - G2) / (Rs / u * x * y * u * u) =
      ((1 + G1) / (Qs / u) - (1 + G2) / (Rs / u)) / (u * (x * y * u)) := by
    field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem rgParams_cP (B : ZBox) (gP lB : AZ) : (rgParams B gP lB).cP = (pgParams B gP lB).cN := rfl
theorem rgParams_cN (B : ZBox) (gP lB : AZ) : (rgParams B gP lB).cN = (pgParams B gP lB).cN := rfl
theorem rgParams_cM (B : ZBox) (gP lB : AZ) : (rgParams B gP lB).cM =
    rdnB ((pgParams B gP lB).cM * (1 + gtLo (rgSo B gP))) := rfl

-- PLACEHOLDER_LOW

end Goldbach1745928.V7.Weight
