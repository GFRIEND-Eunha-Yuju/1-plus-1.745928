import Goldbach1745928.V7.Upper.Num.UCheck
import Goldbach1745928.V7.Upper.Num.UPoint
import Goldbach1745928.V7.Upper.Num.G4Sound

/-! # Facts used by the `U` leaf soundness: table enclosures, ranges on the box, `T₃ ≥ ℓ` -/

namespace Goldbach1745928.V7.Upper.Num

open Sieve

/-- The `U` integrand. -/
noncomputable def hU (t : Fin 3 → ℝ) : ℝ :=
  (vf ((ΘU - (t 0 + t 1 + t 2)) / t 2) -
    vf ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2)) / (t 0 * t 1 * t 2 ^ 2)

namespace ULeaf

theorem s0_cast (d : ULeaf) : ((d.s0 : ℚ) : ℝ) = (d.k0 : ℝ) / 1000 := by simp [s0]

theorem tableA {d : ULeaf} (h1 : 2000 < d.k0) (h2 : d.k0 ≤ 12000) :
    2 < (d.s0 : ℝ) ∧ vf (d.s0 : ℝ) ≤ d.fu0 ∧
      (d.dl : ℝ) ≤ (vF ((d.s0 : ℝ) - 1) - vf d.s0) / d.s0 ∧
      (vF ((d.s0 : ℝ) - 1) - vf d.s0) / d.s0 ≤ d.du := by
  have r0 := G4Leaf.rowF_ok (k := d.k0) (by omega) h2
  have r1 := G4Leaf.rowF_ok (k := d.k0 - 1000) (by omega) (by omega)
  simp only [PRow.ok, Nat.cast_ofNat, Nat.cast_pow] at r0 r1
  have e1 : ((d.k0 - 1000 : ℕ) : ℝ) / 1000 = (d.k0 : ℝ) / 1000 - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1] at r1
  have hk : (2000 : ℝ) < d.k0 := by exact_mod_cast h1
  have hpos : (0 : ℝ) < (d.k0 : ℝ) / 1000 := by positivity
  rw [s0_cast]
  refine ⟨by linarith [show (2 : ℝ) < (d.k0 : ℝ) / 1000 by rw [lt_div_iff₀ (by norm_num)]; linarith],
    ?_, ?_, ?_⟩
  · simpa [fu0, Qs] using r0.2.2.2
  · simp only [dl, s0, Qs]; push_cast
    exact div_le_div_of_nonneg_right (by linarith [r1.1, r0.2.2.2]) hpos.le
  · simp only [du, s0, Qs]; push_cast
    exact div_le_div_of_nonneg_right (by linarith [r1.2.1, r0.2.2.1]) hpos.le

theorem tableP {d : ULeaf} (h1 : 2000 ≤ d.kp) (h2 : d.kp ≤ 12000) :
    (d.flp : ℝ) ≤ vf (d.p : ℝ) ∧ 2 ≤ (d.p : ℝ) := by
  have r0 := G4Leaf.rowF_ok (k := d.kp) (by omega) h2
  simp only [PRow.ok, Nat.cast_ofNat, Nat.cast_pow] at r0
  have hk : (2000 : ℝ) ≤ d.kp := by exact_mod_cast h1
  refine ⟨by simpa [flp, p, Qs] using r0.2.2.1, ?_⟩
  simp only [p]; push_cast; rw [le_div_iff₀ (by norm_num)]; linarith

theorem tableQ {d : ULeaf} (h1 : 2000 ≤ d.kq) (h2 : d.kq ≤ 12000) :
    (d.flq : ℝ) ≤ vf (d.q : ℝ) := by
  have r0 := G4Leaf.rowF_ok (k := d.kq) (by omega) h2
  simp only [PRow.ok, Nat.cast_ofNat, Nat.cast_pow] at r0
  simpa [flq, q, Qs] using r0.2.2.1

/-- Division of an enclosed numerator by `z ∈ [l₂, h₂]`. -/
theorem divLo_le {B : B3} {q : ℚ} {n z : ℝ} (hl : (0 : ℝ) < B.l2) (hz0 : (B.l2 : ℝ) ≤ z)
    (hz1 : z ≤ B.h2) (hn : (q : ℝ) ≤ n) : ((divLo B q : ℚ) : ℝ) ≤ n / z := by
  have hz : 0 < z := hl.trans_le hz0
  unfold divLo
  split_ifs with h
  · have hq : (0 : ℝ) ≤ q := by exact_mod_cast h
    push_cast
    calc (q : ℝ) / B.h2 ≤ q / z := div_le_div_of_nonneg_left hq hz hz1
      _ ≤ n / z := div_le_div_of_nonneg_right hn hz.le
  · have hq : (q : ℝ) < 0 := by exact_mod_cast not_le.mp h
    push_cast
    calc (q : ℝ) / B.l2 ≤ q / z := by
          rw [div_le_div_iff₀ hl hz]; nlinarith
      _ ≤ n / z := div_le_div_of_nonneg_right hn hz.le

theorem le_divHi {B : B3} {q : ℚ} {n z : ℝ} (hl : (0 : ℝ) < B.l2) (hz0 : (B.l2 : ℝ) ≤ z)
    (hz1 : z ≤ B.h2) (hn : n ≤ (q : ℝ)) : n / z ≤ ((divHi B q : ℚ) : ℝ) := by
  have hz : 0 < z := hl.trans_le hz0
  unfold divHi
  split_ifs with h
  · have hq : (0 : ℝ) ≤ q := by exact_mod_cast h
    push_cast
    calc n / z ≤ q / z := div_le_div_of_nonneg_right hn hz.le
      _ ≤ q / B.l2 := div_le_div_of_nonneg_left hq hl hz0
  · have hq : (q : ℝ) < 0 := by exact_mod_cast not_le.mp h
    push_cast
    calc n / z ≤ q / z := div_le_div_of_nonneg_right hn hz.le
      _ ≤ q / B.h2 := by
          rw [div_le_div_iff₀ hz (hl.trans_le (hz0.trans hz1))]; nlinarith

theorem neg_ev (a : A4) (t : Fin 4 → ℝ) : (neg a).ev t = -a.ev t := by
  simp only [neg, A4.ev]; push_cast; ring

theorem ev_le_high (a : A4) {B : B3} {t : Fin 3 → ℝ} (ht : B.Mem t) :
    a.ev (emb t) ≤ ((high a B : ℚ) : ℝ) := by
  have := (neg a).low_le (B3.toBx_mem ht)
  rw [neg_ev] at this
  simp only [high]; push_cast; linarith

theorem nA_ev (t : Fin 3 → ℝ) : nA.ev (emb t) = ΘU - t 0 - t 1 := by
  simp [A4.ev, nA, ΘQ, ΘU]; ring

theorem A_eq (t : Fin 3 → ℝ) (hz : t 2 ≠ 0) :
    (ΘU - (t 0 + t 1 + t 2)) / t 2 = nA.ev (emb t) / t 2 - 1 := by
  rw [nA_ev]; field_simp; ring

theorem nB_ev (d : ULeaf) (t : Fin 3 → ℝ) :
    (nB d).ev (emb t) = d.ell.k + (d.ell.x0 - 1) * t 0 + (d.ell.x1 - 1) * t 1 := by
  simp [A4.ev, nB]

theorem Bl_eq (d : ULeaf) (t : Fin 3 → ℝ) (hz : t 2 ≠ 0) :
    (d.ell.ev (emb t) - (t 0 + t 1 + t 2)) / t 2 = (nB d).ev (emb t) / t 2 + (d.cB : ℝ) := by
  rw [nB_ev, A4.ev_emb]; simp only [cB]; push_cast; field_simp; ring

theorem A_range {B : B3} {t : Fin 3 → ℝ} (ht : B.Mem t) (hl : (0 : ℝ) < B.l2) :
    ((Amin B : ℚ) : ℝ) ≤ (ΘU - (t 0 + t 1 + t 2)) / t 2 ∧
      (ΘU - (t 0 + t 1 + t 2)) / t 2 ≤ ((Amax B : ℚ) : ℝ) := by
  have hz : 0 < t 2 := hl.trans_le ht.2.2.2.2.1
  rw [A_eq t hz.ne']
  have h1 := divLo_le hl ht.2.2.2.2.1 ht.2.2.2.2.2 (nA.low_le (B3.toBx_mem ht))
  have h2 := le_divHi hl ht.2.2.2.2.1 ht.2.2.2.2.2 (ev_le_high nA ht)
  simp only [Amin, Amax]; push_cast
  constructor <;> linarith

theorem B_range (d : ULeaf) {B : B3} {t : Fin 3 → ℝ} (ht : B.Mem t) (hl : (0 : ℝ) < B.l2) :
    ((Bmin B d : ℚ) : ℝ) ≤ (d.ell.ev (emb t) - (t 0 + t 1 + t 2)) / t 2 ∧
      (d.ell.ev (emb t) - (t 0 + t 1 + t 2)) / t 2 ≤ ((Bmax B d : ℚ) : ℝ) := by
  have hz : 0 < t 2 := hl.trans_le ht.2.2.2.2.1
  rw [Bl_eq d t hz.ne']
  have h1 := divLo_le hl ht.2.2.2.2.1 ht.2.2.2.2.2 ((nB d).low_le (B3.toBx_mem ht))
  have h2 := le_divHi hl ht.2.2.2.2.1 ht.2.2.2.2.2 (ev_le_high (nB d) ht)
  simp only [Bmin, Bmax]; push_cast
  constructor <;> linarith

theorem vCap_le_VCap (x y z : ℝ) : vCap x ≤ VCap x y z := by
  unfold VCap
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem vCap_le_T3 (x y z : ℝ) : vCap x ≤ T3Cap x y z := by
  unfold T3Cap; split_ifs
  · exact vCap_le_VCap x y z
  · exact le_rfl

theorem lowT_sound {B : B3} {d : ULeaf} (h : lowT B d = true) {t : Fin 3 → ℝ} (ht : B.Mem t) :
    d.ell.ev (emb t) ≤ T3Cap (t 0) (t 1) (t 2) := by
  unfold lowT at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hmu, hp⟩ := h
  cases hc : capPieces[d.lp]? with
  | none => rw [hc] at hp; simp at hp
  | some p =>
    rw [hc] at hp
    have h1 := Piece.lowOK_sound hp (B3.toBx_mem ht)
    rcases hmu with h0 | hmu
    · have hp0 : p = vPiece 1 0 0 0 none := by
        rw [h0] at hc; simp [capPieces] at hc; exact hc.symm
      have hv : p.val (emb t) = vCap (t 0) := by
        rw [hp0]
        show min (min _ _) _ = _
        rw [vPiece_min]; simp
      rw [hv] at h1
      exact h1.trans (vCap_le_T3 _ _ _)
    · have hx : t 0 ≤ μU := by
        have : ((B.h0 : ℚ) : ℝ) ≤ ((25 / 128 : ℚ) : ℝ) := Rat.cast_le.mpr hmu
        simp only [μU]; push_cast at this; linarith [ht.2.1]
      have hT : T3Cap (t 0) (t 1) (t 2) = VCap (t 0) (t 1) (t 2) := by simp [T3Cap, hx]
      rw [hT]
      exact h1.trans (val_le_VCap hc (emb t))

end ULeaf

end Goldbach1745928.V7.Upper.Num
