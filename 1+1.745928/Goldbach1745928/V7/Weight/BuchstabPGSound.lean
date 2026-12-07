import Goldbach1745928.V7.Weight.BuchstabPGCell
import Goldbach1745928.V7.Weight.BuchstabPairRed

/-!
# Soundness of the pair-gain cell bound (eunha2)

`pgKf a b c d x y u` is the gain integrand of `pairGain` (extended by `0`). On an open cell
passing `pgIntOk`/`pgFinOk`: `(pgParams …).toPGL.low ≤ pgKf`.
-/

namespace Goldbach1745928.V7.Weight

open Real
open scoped Classical

/-- The gain integrand of the pair tree. -/
noncomputable def pgKf (a b c d : ℝ) (x y u : ℝ) : ℝ :=
  if (![x, y] : Fin 2 → ℝ) ∈ pairDomain a b c d ∩ pairPos δPair ∧ hRoot ≤ u ∧ u < α3 then
    (pU (pairR ![x, y] / u - 1) - pU ((pairCap3 (Fin.snoc ![x, y] u) - x - y - u) / u)) /
      (u * (x * y * u))
  else 0

theorem pairCap3_snoc (x y u : ℝ) :
    pairCap3 (Fin.snoc (![x, y] : Fin 2 → ℝ) u) = max (pairCap ![x, y]) (level3 x y u) := by
  unfold pairCap3
  simp only [Fin.init_snoc]
  rfl

theorem pgKf_nonneg {a b c d x y u : ℝ} (hc : 0 < c) : 0 ≤ pgKf a b c d x y u := by
  unfold pgKf
  split_ifs with h
  · obtain ⟨⟨hD, -⟩, hu, -⟩ := h
    have hy : c ≤ y := hD.2.2.1
    have hyx : y < x := hD.2.2.2.2
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num [hRoot]) hu
    apply div_nonneg _ (by have : 0 < y := by linarith
                           have : 0 < x := by linarith
                           positivity)
    rw [sub_nonneg]
    apply pU_anti
    rw [pairCap3_snoc]
    have : pairCap ![x, y] ≤ max (pairCap ![x, y]) (level3 x y u) := le_max_left _ _
    have e : pairR ![x, y] / u - 1 = (pairCap ![x, y] - x - y - u) / u := by
      unfold pairR; field_simp; simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hu0.le
  · exact le_rfl

/-! ## Closed-box bounds -/

def ZBox.Cl (B : ZBox) (x y u : ℝ) : Prop :=
  (B.x0 : ℝ) ≤ pgM * x ∧ pgM * x ≤ B.x1 ∧ (B.y0 : ℝ) ≤ pgM * y ∧ pgM * y ≤ B.y1 ∧
    (B.u0 : ℝ) ≤ pgM * u ∧ pgM * u ≤ B.u1

theorem ZBox.In.cl {B : ZBox} {x y u : ℝ} (h : B.In x y u) : B.Cl x y u :=
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩

theorem mnbZ_le_cl {a : AZ} {B : ZBox} {x y u : ℝ} (h : B.Cl x y u) :
    (mnbZ a B : ℝ) ≤ azR a x y u := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [mnbZ, azR]; push_cast
  have := min_mul_le' (c := (a.2.1 : ℝ)) h1 h2
  have := min_mul_le' (c := (a.2.2.1 : ℝ)) h3 h4
  have := min_mul_le' (c := (a.2.2.2 : ℝ)) h5 h6
  linarith

theorem le_mxbZ_cl {a : AZ} {B : ZBox} {x y u : ℝ} (h : B.Cl x y u) :
    azR a x y u ≤ (mxbZ a B : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [mxbZ, azR]; push_cast
  have := le_max_mul' (c := (a.2.1 : ℝ)) h1 h2
  have := le_max_mul' (c := (a.2.2.1 : ℝ)) h3 h4
  have := le_max_mul' (c := (a.2.2.2 : ℝ)) h5 h6
  linarith

theorem pgS_pos : 0 < pgS := by rw [pgS_eq]; norm_num

theorem azR_sXYU (x y u : ℝ) : azR sXYUZ x y u = pgS * (x + y + u) := by
  rw [pgS_eq]; simp only [azR, sXYUZ, pgM]; push_cast; ring

theorem azR_act23 (x y u : ℝ) : azR act23Z x y u = pgS * (2 * x + y + u) := by
  rw [pgS_eq]; simp only [azR, act23Z, pgM]; push_cast; ring

theorem azR_halfZ (x y u : ℝ) : azR halfZ x y u = pgS / 2 := by
  rw [pgS_eq]; simp only [azR, halfZ]; push_cast; ring

/-! ## The `κ`-shifted affine bounds -/

theorem lmaxZ_ge' (f : AZ → ℤ) (l : List AZ) (init : ℤ) {a : AZ} (ha : a ∈ l) :
    f a ≤ lmaxZ f init l := (lmaxZ_ge f l init).2 a ha

theorem pgGP_ge {B : ZBox} {x y u : ℝ} (h : B.Cl x y u) :
    ∀ g ∈ pgGL B, azR g x y u ≤ azR (pgGP B) x y u := by
  intro g hg
  unfold pgGP
  simp only
  set g0 := azSub 0 (argminZ (B.x0 + B.x1) (B.y0 + B.y1) (B.u0 + B.u1) (azSub 0 halfZ)
    ((pgGL B).map fun g => azSub 0 g))
  set k := lmaxZ (fun g => mxbZ (azSub g g0) B) 0 (pgGL B)
  have h1 := le_mxbZ_cl (a := azSub g g0) h
  rw [azR_sub] at h1
  have h2 : (mxbZ (azSub g g0) B : ℝ) ≤ k := by exact_mod_cast lmaxZ_ge' _ _ 0 hg
  have e : azR (g0.1 + k, g0.2) x y u = azR g0 x y u + k := by simp only [azR]; push_cast; ring
  rw [e]; linarith

theorem pgLB_le {B : ZBox} {x y u : ℝ} (h : B.Cl x y u) :
    ∀ a ∈ pgA, azR (pgLB B) x y u ≤ azR a x y u := by
  intro a ha
  unfold pgLB
  simp only
  set a0 := amB B pgA
  set k := lmaxZ (fun a => -mnbZ (azSub a a0) B) 0 pgA
  have h1 := mnbZ_le_cl (a := azSub a a0) h
  rw [azR_sub] at h1
  have h2 : (-mnbZ (azSub a a0) B : ℝ) ≤ k := by exact_mod_cast lmaxZ_ge' _ _ 0 ha
  have e : azR (a0.1 - k, a0.2) x y u = azR a0 x y u - k := by simp only [azR]; push_cast; ring
  rw [e]; linarith

/-! ## Bounds of `pairCapRaw` -/

theorem pairCapRaw_pair {x y : ℝ} (hx : x ≤ 25 / 128) : pairCapRaw ![x, y] =
    max (max (max (capV1 x) (capV1 y)) (max (capV1 (x + y)) (capW x y (9 / 100))))
      (max (capW x (9 / 100) y) (1 / 2)) := by
  unfold pairCapRaw
  split_ifs with h
  · simp
  · exact absurd (by simpa using hx) h

theorem capW_nonneg' {x y z : ℝ} (hx : -1 < x) : 0 ≤ capW x y z := by
  unfold capW psi
  split_ifs with h
  · linarith
  · exact le_rfl

theorem amB_mem (B : ZBox) {l : List AZ} (hl : l ≠ []) : amB B l ∈ l := by
  have h := argminZ_mem (B.x0 + B.x1) (B.y0 + B.y1) (B.u0 + B.u1) l (l.headD 0)
  unfold amB
  rcases List.mem_cons.1 h with h | h
  · rw [h]; cases l with
    | nil => exact absurd rfl hl
    | cons a l => simp
  · exact h

theorem lminB_le {B : ZBox} {l : List AZ} {a : AZ} (ha : a ∈ l) : lminB B l ≤ mnbZ a B :=
  (lminZ_le _ l _).2 a ha

theorem pg_lo_capV1 {B : ZBox} {x y u t : ℝ} {p q r : ℤ} (hB : B.In x y u)
    (ht : t = p * x + q * y + r * u) : (lminB B (vpZ p q r) : ℝ) ≤ pgS * capV1 t :=
  le_capV1_vpZ ht fun a ha => le_trans (by exact_mod_cast lminB_le ha) (mnbZ_le hB)

theorem pg_lo_capW {B : ZBox} {x y u τ : ℝ} {A0 A1 A2 : AZ} (hB : B.In x y u) (_hx : -1 < x)
    (hτ : 0 ≤ τ)
    (e : τ = psi (min (min (azR A0 x y u) (azR A1 x y u)) (azR A2 x y u)) (azR halfXZ x y u)) :
    (wloB B [A0, A1, A2] : ℝ) ≤ τ := by
  unfold wloB
  split_ifs with h
  · rw [List.all_eq_true] at h
    exact psiTermZ_ge hB e (fun a ha => by simpa using h a ha)
      (fun a ha => by exact_mod_cast lminB_le ha)
  · simpa using hτ

theorem pg_plo_le {B : ZBox} {x y u : ℝ} (hB : B.In x y u) (hx0 : 0 < x) (hx : x ≤ 25 / 128) :
    (pgPlo B : ℝ) ≤ pgS * pairCapRaw ![x, y] := by
  rw [pairCapRaw_pair hx]
  have h1 := pg_lo_capV1 (p := 1) (q := 0) (r := 0) (t := x) hB (by push_cast; ring)
  have h2 := pg_lo_capV1 (p := 1) (q := 1) (r := 0) (t := x + y) hB (by push_cast; ring)
  have hS := pgS_pos
  have h3 := pg_lo_capW (A0 := wA0Z) (A1 := wA1Z) (A2 := wA2Z) hB (by linarith)
    (mul_nonneg hS.le (capW_nonneg' (y := y) (z := 9 / 100) (by linarith))) (capW_AZ x y u)
  have h4 := pg_lo_capW (A0 := wB0Z) (A1 := wB1Z) (A2 := wB2Z) hB (by linarith)
    (mul_nonneg hS.le (capW_nonneg' (y := 9 / 100) (z := y) (by linarith))) (capW_BZ x y u)
  have hh : (1068288000000 : ℝ) = pgS * (1 / 2) := by rw [pgS_eq]; norm_num
  unfold pgPlo
  push_cast
  rw [hh]
  change (wloB B [wA0Z, wA1Z, wA2Z] : ℝ) ≤ _ at h3
  change (wloB B [wB0Z, wB1Z, wB2Z] : ℝ) ≤ _ at h4
  simp only [wAZ, wBZ]
  set R := max (max (max (capV1 x) (capV1 y)) (max (capV1 (x + y)) (capW x y (9 / 100))))
      (max (capW x (9 / 100) y) (1 / 2))
  have k : ∀ τ : ℝ, τ ≤ R → pgS * τ ≤ pgS * R := fun τ h => mul_le_mul_of_nonneg_left h hS.le
  have t1 : capV1 x ≤ R := by simp only [R, le_max_iff, le_refl, true_or]
  have t2 : capV1 (x + y) ≤ R := by simp only [R, le_max_iff, le_refl, true_or, or_true]
  have t3 : capW x y (9 / 100) ≤ R := by simp only [R, le_max_iff, le_refl, true_or, or_true]
  have t4 : capW x (9 / 100) y ≤ R := by simp only [R, le_max_iff, le_refl, true_or, or_true]
  have t5 : (1 / 2 : ℝ) ≤ R := by simp only [R, le_max_iff, le_refl, or_true]
  exact max_le (max_le (h1.trans (k _ t1)) (h2.trans (k _ t2)))
    (max_le (max_le (h3.trans (k _ t3)) (h4.trans (k _ t4))) (k _ t5))

theorem pg_raw_le_gP {B : ZBox} {x y u : ℝ} (hB : B.In x y u) (hx : x ≤ 25 / 128) :
    pgS * pairCapRaw ![x, y] ≤ azR (pgGP B) x y u := by
  have hG := pgGP_ge hB.cl
  have mem : ∀ g ∈ pgGL B, pgS * 0 + azR g x y u ≤ azR (pgGP B) x y u := fun g hg => by
    simpa using hG g hg
  have hv : ∀ {p q r : ℤ} {t : ℝ}, t = p * x + q * y + r * u → amB B (vpZ p q r) ∈ pgGL B →
      pgS * capV1 t ≤ azR (pgGP B) x y u := fun ht hm =>
    (capV1_le_vpZ ht _ (amB_mem B (by simp [vpZ]))).trans (hG _ hm)
  have hw : ∀ {A0 A1 A2 : AZ} {τ : ℝ},
      τ = psi (min (min (azR A0 x y u) (azR A1 x y u)) (azR A2 x y u)) (azR halfXZ x y u) →
      amB B [A0, A1, A2] ∈ pgGL B → τ ≤ azR (pgGP B) x y u := fun e hm => by
    rcases psiTermZ_le e _ (amB_mem B (by simp)) with h | h
    · refine h.trans ?_
      rw [← azR_halfZ x y u]; exact hG _ (by simp [pgGL])
    · exact h.trans (hG _ hm)
  rw [pairCapRaw_pair hx]
  repeat rw [mul_max_of_nonneg _ _ pgS_pos.le]
  refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (max_le ?_ ?_)
  · exact hv (p := 1) (q := 0) (r := 0) (by push_cast; ring) (by simp [pgGL])
  · exact hv (p := 0) (q := 1) (r := 0) (by push_cast; ring) (by simp [pgGL])
  · exact hv (p := 1) (q := 1) (r := 0) (by push_cast; ring) (by simp [pgGL])
  · exact hw (capW_AZ x y u) (by simp [pgGL, wAZ])
  · exact hw (capW_BZ x y u) (by simp [pgGL, wBZ])
  · have := hG halfZ (by simp [pgGL])
    rw [azR_halfZ] at this; linarith

/-! ## Profile facts -/

theorem pgG_eq_zero {t : ℝ} (ht : t ≤ 2) : pgG t = 0 := by
  unfold pgG
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
    rw [Set.uIcc_of_ge ht] at hs
    exact cert_profileLower_of_le_two hs.2]
  simp

theorem pU_eq_G' {s : ℝ} (h1 : 1 ≤ s) (h5 : s ≤ 5) : pU s = (1 + pgG (s - 1)) / s := by
  rcases le_total s 3 with h3 | h3
  · rw [pU_eq h1, cert_profileUpper_of_le_three h3, pgG_eq_zero (by linarith)]; ring
  · exact pU_eq_G h3 h5

theorem rdnB_le (q : ℚ) : rdnB q ≤ q := by
  unfold rdnB; rw [div_le_iff₀ (by norm_num)]; exact Int.floor_le _

theorem le_rupB (q : ℚ) : q ≤ rupB q := by
  unfold rupB; rw [le_div_iff₀ (by norm_num)]; exact Int.le_ceil _

theorem pgG_nonneg' (t : ℝ) : 0 ≤ pgG t := by
  rcases le_total t 2 with h | h
  · rw [pgG_eq_zero h]
  · exact pgG_nonneg h

/-- The real cell parameters. -/
noncomputable def PGQ.toPGL (c : PGQ) : PGL :=
  ⟨c.n0, c.nx, c.ny, c.nu, c.q0, c.qx, c.qy, c.r0, c.rx, c.ry, c.ρ, c.cM, c.cP, c.cN⟩

theorem azR_div_S (a : AZ) (x y u : ℝ) : azR a x y u / pgS =
    (a.1 : ℝ) / (26707200 * 80000) + (a.2.1 : ℝ) / 26707200 * x + (a.2.2.1 : ℝ) / 26707200 * y +
      (a.2.2.2 : ℝ) / 26707200 * u := by
  rw [pgS_eq]; simp only [azR, pgM]; push_cast; field_simp; ring

/-! ## The pointwise bound -/

theorem prod5_le {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (k1 : a1 ≤ b1) (k2 : a2 ≤ b2) (k3 : a3 ≤ b3) (k4 : a4 ≤ b4)
    (k5 : a5 ≤ b5) : a1 * a2 * a3 * a4 * a5 ≤ b1 * b2 * b3 * b4 * b5 := by
  have := mul_le_mul k1 k2 h2 (h1.trans k1)
  have := mul_le_mul this k3 h3 (mul_nonneg (h1.trans k1) (h2.trans k2))
  have := mul_le_mul this k4 h4 (by have := h1.trans k1; have := h2.trans k2
                                    have := h3.trans k3; positivity)
  exact mul_le_mul this k5 h5 (by have := h1.trans k1; have := h2.trans k2
                                  have := h3.trans k3; have := h4.trans k4; positivity)

theorem pos5 {a1 a2 a3 a4 a5 : ℝ} (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) (h4 : 0 < a4)
    (h5 : 0 < a5) : 0 < a1 * a2 * a3 * a4 * a5 := by positivity

theorem pg_kf_alg {x y u Qs Rs G1 G2 pu pn : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (hQ : 0 < Qs) (hR : 0 < Rs) (hpu : (1 + G1) / (Qs / u) ≤ pu) (hpn : pn ≤ (1 + G2) / (Rs / u)) :
    (Rs - Qs) / (x * y * u * Qs * Rs) + G1 / (Qs / u * x * y * u * u) -
      G2 / (Rs / u * x * y * u * u) ≤ (pu - pn) / (u * (x * y * u)) := by
  have hd : 0 < u * (x * y * u) := by positivity
  have e : (Rs - Qs) / (x * y * u * Qs * Rs) + G1 / (Qs / u * x * y * u * u) -
      G2 / (Rs / u * x * y * u * u) = ((1 + G1) / (Qs / u) - (1 + G2) / (Rs / u)) / (u * (x * y * u)) := by
    field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-- Real form of the domain. -/
noncomputable def zdR (dm : ZDom) : ℝ × ℝ × ℝ × ℝ :=
  ((dm.1 : ℝ) / 80000, (dm.2.1 : ℝ) / 80000, (dm.2.2.1 : ℝ) / 80000, (dm.2.2.2 : ℝ) / 80000)

set_option maxHeartbeats 1600000 in
theorem pg_low_le (dm : ZDom) (B : ZBox) (hok : pgIntOk dm B (pgGP B) (pgLB B) = true)
    (hfin : pgFinOk B (pgGP B) (pgLB B) (pgParams B (pgGP B) (pgLB B)) = true)
    {x y u : ℝ} (hB : B.In x y u) :
    (pgParams B (pgGP B) (pgLB B)).toPGL.low x y u ≤
      pgKf (zdR dm).1 (zdR dm).2.1 (zdR dm).2.2.1 (zdR dm).2.2.2 x y u := by
  set gP := pgGP B
  set lB := pgLB B
  simp only [pgIntOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, hnum, hq0, hsl, hd1, hgu⟩, hact⟩ := hok
  simp only [pgFinOk, decide_eq_true_eq] at hfin
  obtain ⟨hsoh, hsh, -⟩ := hfin
  obtain ⟨bx0, bx1, by0, by1, bu0, bu1⟩ := hB
  have hM : (pgM : ℝ) = 80000 := by norm_num [pgM]
  rw [hM] at bx0 bx1 by0 by1 bu0 bu1
  have cast : ∀ {p q : ℤ}, p ≤ q → (p : ℝ) ≤ q := fun h => by exact_mod_cast h
  have castl : ∀ {p q : ℤ}, p < q → (p : ℝ) < q := fun h => by exact_mod_cast h
  have e1 := cast d1; have e2 := cast d2; have e3 := cast d3; have e4 := cast d4
  have e5 := cast d5; have e6 := cast d6; have e8 := cast d8; have e9 := castl d9
  have e12 := cast d12
  push_cast at e6 e8 e9 e12
  -- coordinates
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hu0 : (1 : ℝ) / 500 < u := by linarith
  have hu1 : u < 9 / 100 := by linarith
  have hx25 : x ≤ 25 / 128 := by linarith
  have hyx : y < x := by linarith
  have hBin : B.In x y u := ⟨by rw [hM]; exact bx0, by rw [hM]; exact bx1, by rw [hM]; exact by0,
    by rw [hM]; exact by1, by rw [hM]; exact bu0, by rw [hM]; exact bu1⟩
  -- the cap
  have hplo := pg_plo_le hBin hx0 hx25
  have hgP := pg_raw_le_gP (B := B) hBin hx25
  have hS := pgS_eq
  have e13 := castl d13
  push_cast at e13
  have hraw : x + y + 2 * (9 / 100) + δPair < pairCapRaw ![x, y] := by
    have : (26707200 : ℝ) * (B.x1 + B.y1) + 384583680000 + 1 ≤ pgPlo B := by
      have := Int.add_one_le_of_lt d13; exact_mod_cast this
    rw [hS] at hplo
    have hxy : (26707200 : ℝ) * 80000 * (x + y) ≤ 26707200 * (B.x1 + B.y1) := by nlinarith
    unfold δPair; nlinarith
  have hcap : pairCap ![x, y] = pairCapRaw ![x, y] := by
    unfold pairCap
    rw [if_pos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold δPair at hraw; linarith
  have hdom : (![x, y] : Fin 2 → ℝ) ∈ pairDomain (zdR dm).1 (zdR dm).2.1 (zdR dm).2.2.1
      (zdR dm).2.2.2 ∩ pairPos δPair := by
    refine ⟨?_, ?_⟩
    · simp only [pairDomain, zdR, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨by linarith, by linarith, by linarith, by linarith, hyx⟩
    · simp only [pairPos, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hcap]; unfold α3; linarith
  have hKf : pgKf (zdR dm).1 (zdR dm).2.1 (zdR dm).2.2.1 (zdR dm).2.2.2 x y u =
      (pU (pairR ![x, y] / u - 1) - pU ((pairCap3 (Fin.snoc ![x, y] u) - x - y - u) / u)) /
        (u * (x * y * u)) := by
    unfold pgKf
    rw [if_pos ⟨hdom, by unfold hRoot; linarith, by unfold α3; linarith⟩]
  rw [hKf]
  -- the third cap
  have hA : ∀ a ∈ pgA, pgS * (2 * x + y + u) < azR a x y u := fun a ha => by
    have h1 := mnbZ_le (a := azSub a act23Z) hBin
    rw [azR_sub, azR_act23] at h1
    have h2 : (0 : ℝ) < mnbZ (azSub a act23Z) B := by exact_mod_cast hact a ha
    linarith
  have hv23 : 2 * x + y + u < capV1 (y + u) := by
    have := capV1_vpZ (p := 0) (q := 1) (r := 1) (x := x) (y := y) (u := u) (t := y + u)
      (by push_cast; ring)
    have a0 := hA (vp0Z 0 1 1) (by simp [pgA, vpZ]); have a1 := hA (vp1Z 0 1 1) (by simp [pgA, vpZ])
    have a2 := hA (vp2Z 0 1 1) (by simp [pgA, vpZ])
    have : pgS * (2 * x + y + u) < pgS * capV1 (y + u) := by
      rw [this]; exact lt_min (lt_min a0 a1) a2
    exact lt_of_mul_lt_mul_left this pgS_pos.le
  have hC3 : capV1 (y + u) ≤ pairCap3 (Fin.snoc ![x, y] u) := by
    rw [pairCap3_snoc]
    refine le_trans ?_ (le_max_right _ _)
    unfold level3
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    unfold psiLt; rw [if_pos (by linarith)]
  have hlB : azR lB x y u ≤ pgS * capV1 (y + u) :=
    le_capV1_vpZ (p := 0) (q := 1) (r := 1) (by push_cast; ring)
      fun a ha => pgLB_le hBin.cl a ha
  -- real values
  set gR := azR gP x y u / pgS with hgR
  set lR := azR lB x y u / pgS with hlR
  have hSp := pgS_pos
  have hPg : pairCap ![x, y] ≤ gR := by
    rw [hcap, hgR, le_div_iff₀ hSp]; linarith
  have hlg : gR ≤ lR := by
    have h1 := mnbZ_le (a := azSub lB gP) hBin
    rw [azR_sub] at h1
    have h2 : (0 : ℝ) ≤ mnbZ (azSub lB gP) B := by exact_mod_cast hnum
    rw [hgR, hlR]; exact div_le_div_of_nonneg_right (by linarith) hSp.le
  have hlC : lR ≤ pairCap3 (Fin.snoc ![x, y] u) := by
    rw [hlR, div_le_iff₀ hSp]; nlinarith
  have hP18 : x + y + 18 / 100 < pairCap ![x, y] := by rw [hcap]; unfold δPair at hraw; linarith
  set Qs := gR - x - y - u
  set Rs := lR - x - y - u
  have hu : 0 < u := by linarith
  have hQs : u < Qs := by simp only [Qs]; linarith
  have hRs : Qs ≤ Rs := by simp only [Qs, Rs]; linarith
  -- s'' ≤ 5, σ' ≤ 5
  have eQ : Qs = azR (azSub gP sXYUZ) x y u / pgS := by
    rw [azR_sub, azR_sXYU]; simp only [Qs, hgR]; field_simp; ring
  have eR : Rs = azR (azSub lB sXYUZ) x y u / pgS := by
    rw [azR_sub, azR_sXYU]; simp only [Rs, hlR]; field_simp; ring
  have hD1 : Qs ≤ (mxbZ (azSub gP sXYUZ) B : ℝ) / pgS := by
    rw [eQ]; exact div_le_div_of_nonneg_right (le_mxbZ hBin) hSp.le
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
    have hm : (0 : ℝ) ≤ (mxbZ (azSub gP sXYUZ) B : ℝ) / pgS := by
      exact div_nonneg hd1R.le hSp.le
    calc _ ≤ (mxbZ (azSub gP sXYUZ) B : ℝ) / pgS * (26707200 * (80000 * u)) :=
          mul_le_mul hD1 (by linarith) (by positivity) hm
      _ = _ := by rw [hS]; ring
  have hshU : Rs / u ≤ (mxbZ (azSub lB sXYUZ) B : ℝ) / (26707200 * B.u0) := by
    rw [div_le_div_iff₀ hu (by positivity)]
    have hm : (0 : ℝ) ≤ (mxbZ (azSub lB sXYUZ) B : ℝ) / pgS := by
      exact div_nonneg (hslR.le.trans ((mnbZ_le hBin).trans (le_mxbZ hBin))) hSp.le
    calc _ ≤ (mxbZ (azSub lB sXYUZ) B : ℝ) / pgS * (26707200 * (80000 * u)) :=
          mul_le_mul hD2 (by linarith) (by positivity) hm
      _ = _ := by rw [hS]; ring
  -- profile values
  have hso : pairR ![x, y] / u - 1 = (pairCap ![x, y] - x - y - u) / u := by
    unfold pairR; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp
  have hso1 : 1 ≤ (pairCap ![x, y] - x - y - u) / u := by
    rw [le_div_iff₀ hu]; linarith
  have hso2 : (pairCap ![x, y] - x - y - u) / u ≤ Qs / u :=
    div_le_div_of_nonneg_right (by simp only [Qs]; linarith) hu.le
  have hsn : Rs / u ≤ (pairCap3 (Fin.snoc ![x, y] u) - x - y - u) / u :=
    div_le_div_of_nonneg_right (by simp only [Rs]; linarith) hu.le
  have hQ1 : 1 ≤ Qs / u := hso1.trans hso2
  have hR1 : 1 ≤ Rs / u := hQ1.trans (div_le_div_of_nonneg_right hRs hu.le)
  have hpu : (1 + pgG (Qs / u - 1)) / (Qs / u) ≤ pU (pairR ![x, y] / u - 1) := by
    rw [hso, ← pU_eq_G' hQ1 (hsoU.trans hsohR)]; exact pU_anti hso2
  have hpn : pU ((pairCap3 (Fin.snoc ![x, y] u) - x - y - u) / u) ≤
      (1 + pgG (Rs / u - 1)) / (Rs / u) := by
    rw [← pU_eq_G' hR1 (hshU.trans hshR)]; exact pU_anti hsn
  have hQs0 : 0 < Qs := by linarith
  have hRs0 : 0 < Rs := by linarith
  refine le_trans ?_ (pg_kf_alg hx0 hy0 hu hQs0 hRs0 hpu hpn)
  set c := pgParams B gP lB with hc
  have hgu' : (gP.2.2.2 : ℝ) = 0 := by exact_mod_cast hgu
  -- the affine parts
  have hN : c.toPGL.N x y u = Rs - Qs := by
    have h1 : Rs - Qs = azR (azSub lB gP) x y u / pgS := by
      rw [azR_sub]; simp only [Rs, Qs, hlR, hgR]; field_simp; ring
    rw [h1, azR_div_S]
    simp only [hc, PGQ.toPGL, PGL.N, pgParams]; push_cast; ring
  have hQ : c.toPGL.Q x y / u - 2 = Qs / u - 1 := by
    have h1 : c.toPGL.Q x y = Qs + u := by
      simp only [Qs, hgR]; rw [azR_div_S, hgu']
      simp only [hc, PGQ.toPGL, PGL.Q, pgParams]; push_cast; ring
    rw [h1]; field_simp; ring
  have hR : c.toPGL.R x y / u + (c.toPGL.ρ - 1) = Rs / u - 1 := by
    have h1 : c.toPGL.R x y + c.toPGL.ρ * u = Rs := by
      simp only [Rs, hlR]; rw [azR_div_S]
      simp only [hc, PGQ.toPGL, PGL.R, pgParams]; push_cast; ring
    rw [← h1]; field_simp; ring
  -- the constants
  set mg : ℝ := (mxbZ (azSub gP sXYUZ) B : ℝ)
  set ml : ℝ := (mxbZ (azSub lB sXYUZ) B : ℝ)
  set sl : ℝ := (mnbZ (azSub lB sXYUZ) B : ℝ)
  have hcM : (c.toPGL.cM : ℝ) ≤ 1 / ((B.x1 / 80000) * (B.y1 / 80000) * (B.u1 / 80000) *
      (mg / (26707200 * 80000)) * (ml / (26707200 * 80000))) := by
    have h := (Rat.cast_le (K := ℝ)).2 (rdnB_le (1 / ((B.x1 / 80000 : ℚ) * (B.y1 / 80000) *
      (B.u1 / 80000) * ((mxbZ (azSub gP sXYUZ) B : ℚ) / (26707200 * 80000)) *
      ((mxbZ (azSub lB sXYUZ) B : ℚ) / (26707200 * 80000)))))
    simp only [hc, PGQ.toPGL, pgParams]
    push_cast at h ⊢; exact h
  have hcP : (c.toPGL.cP : ℝ) ≤ 1 / (mg / (26707200 * B.u0) * (B.x1 / 80000) * (B.y1 / 80000) *
      (B.u1 / 80000) * (B.u1 / 80000)) := by
    have h := (Rat.cast_le (K := ℝ)).2 (rdnB_le (1 / ((mxbZ (azSub gP sXYUZ) B : ℚ) /
      (26707200 * B.u0) * (B.x1 / 80000) * (B.y1 / 80000) * (B.u1 / 80000) * (B.u1 / 80000))))
    simp only [hc, PGQ.toPGL, pgParams]
    push_cast at h ⊢; exact h
  have hcN : 1 / (sl / (26707200 * B.u1) * (B.x0 / 80000) * (B.y0 / 80000) *
      (B.u0 / 80000) * (B.u0 / 80000)) ≤ (c.toPGL.cN : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 (le_rupB (1 / ((mnbZ (azSub lB sXYUZ) B : ℚ) /
      (26707200 * B.u1) * (B.x0 / 80000) * (B.y0 / 80000) * (B.u0 / 80000) * (B.u0 / 80000))))
    simp only [hc, PGQ.toPGL, pgParams]
    push_cast at h ⊢; exact h
  have hG1 := pgG_nonneg' (Qs / u - 1)
  have hG2 := pgG_nonneg' (Rs / u - 1)
  have hx1 : x ≤ B.x1 / 80000 := by linarith only [bx1]
  have hy1 : y ≤ B.y1 / 80000 := by linarith only [by1]
  have hu1' : u ≤ B.u1 / 80000 := by linarith only [bu1]
  have hx0' : (B.x0 : ℝ) / 80000 ≤ x := by linarith only [bx0]
  have hy0' : (B.y0 : ℝ) / 80000 ≤ y := by linarith only [by0]
  have hu0'' : (B.u0 : ℝ) / 80000 ≤ u := by linarith only [bu0]
  have hSv : pgS = 26707200 * 80000 := by rw [hS]; norm_num
  rw [hSv] at hD1 hD2 hSL
  have hX0 : (0 : ℝ) < B.x0 := by linarith only [e5, e9, d10, castl d10]
  have hY0 : (0 : ℝ) < B.y0 := e9
  -- term 1
  have t1 : c.toPGL.cM * (Rs - Qs) ≤ (Rs - Qs) / (x * y * u * Qs * Rs) := by
    have hK : x * y * u * Qs * Rs ≤ (B.x1 / 80000) * (B.y1 / 80000) * (B.u1 / 80000) *
        (mg / (26707200 * 80000)) * (ml / (26707200 * 80000)) :=
      prod5_le hx0.le hy0.le hu.le hQs0.le hRs0.le hx1 hy1 hu1' hD1 hD2
    have hK0 : 0 < x * y * u * Qs * Rs := pos5 hx0 hy0 hu hQs0 hRs0
    calc c.toPGL.cM * (Rs - Qs) ≤ 1 / ((B.x1 / 80000) * (B.y1 / 80000) * (B.u1 / 80000) *
          (mg / (26707200 * 80000)) * (ml / (26707200 * 80000))) * (Rs - Qs) :=
          mul_le_mul_of_nonneg_right hcM (by linarith only [hRs])
      _ ≤ 1 / (x * y * u * Qs * Rs) * (Rs - Qs) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hK0 hK) (by linarith only [hRs])
      _ = _ := by ring
  -- term 2
  have t2 : c.toPGL.cP * pgG (Qs / u - 1) ≤ pgG (Qs / u - 1) / (Qs / u * x * y * u * u) := by
    have hK : Qs / u * x * y * u * u ≤ mg / (26707200 * B.u0) * (B.x1 / 80000) * (B.y1 / 80000) *
        (B.u1 / 80000) * (B.u1 / 80000) :=
      prod5_le (div_pos hQs0 hu).le hx0.le hy0.le hu.le hu.le hsoU hx1 hy1 hu1' hu1'
    have hK0 : 0 < Qs / u * x * y * u * u := pos5 (div_pos hQs0 hu) hx0 hy0 hu hu
    calc c.toPGL.cP * pgG (Qs / u - 1) ≤ 1 / (mg / (26707200 * B.u0) * (B.x1 / 80000) *
          (B.y1 / 80000) * (B.u1 / 80000) * (B.u1 / 80000)) * pgG (Qs / u - 1) :=
          mul_le_mul_of_nonneg_right hcP hG1
      _ ≤ 1 / (Qs / u * x * y * u * u) * pgG (Qs / u - 1) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hK0 hK) hG1
      _ = _ := by ring
  -- term 3
  have t3 : pgG (Rs / u - 1) / (Rs / u * x * y * u * u) ≤ c.toPGL.cN * pgG (Rs / u - 1) := by
    have hU1 : (0 : ℝ) < B.u1 := by linarith only [hu0', castl d7]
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
    calc pgG (Rs / u - 1) / (Rs / u * x * y * u * u) = 1 / (Rs / u * x * y * u * u) *
          pgG (Rs / u - 1) := (one_div_mul_eq_div _ _).symm
      _ ≤ 1 / (sl / (26707200 * B.u1) * (B.x0 / 80000) * (B.y0 / 80000) * (B.u0 / 80000) *
          (B.u0 / 80000)) * pgG (Rs / u - 1) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hK0 hK) hG2
      _ ≤ _ := mul_le_mul_of_nonneg_right hcN hG2
  unfold PGL.low
  rw [hN, hQ, hR]
  linarith only [t1, t2, t3]

end Goldbach1745928.V7.Weight
