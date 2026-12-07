import Goldbach1745928.V7.Upper.Num.G4Sound
import Goldbach1745928.V7.Upper.BoxLimit5

/-! # Soundness of the `G₄` leaf value: pointwise minorant and integral -/

namespace Goldbach1745928.V7.Upper.Num

open Set Finset MeasureTheory Sieve

namespace G4Leaf

theorem rowF_ok {k : ℕ} (h1 : 1000 ≤ k) (h2 : k ≤ 12000) : (rowF k).ok 1000 (10 ^ 14) k := by
  rw [rowF, profTree_get h2]; exact profTable_ok h1 h2

/-- The table enclosures used by a leaf. -/
theorem table_facts {d : G4Leaf} (hX : 1000 < d.k0) (h0 : d.k0 ≤ 12000) (hx0 : 1000 ≤ d.kx0)
    (hx1 : d.kx1 ≤ 12000) (hx01 : d.kx0 < d.kx1) :
    (d.Fl0 : ℝ) ≤ vF (d.s0 : ℝ) ∧
      (d.dl : ℝ) ≤ (vf ((d.s0 : ℝ) - 1) - vF d.s0) / d.s0 ∧
      (vf ((d.s0 : ℝ) - 1) - vF d.s0) / d.s0 ≤ d.du ∧
      vF (d.x0 : ℝ) ≤ d.Fu0 ∧ vF (d.x1 : ℝ) ≤ d.Fu1 := by
  have r0 := rowF_ok (k := d.k0) hX.le h0
  have rx0 := rowF_ok (k := d.kx0) hx0 (by omega)
  have rx1 := rowF_ok (k := d.kx1) (by omega) hx1
  simp only [PRow.ok, Nat.cast_ofNat, Nat.cast_pow] at r0 rx0 rx1
  have es0 : ((d.s0 : ℚ) : ℝ) = (d.k0 : ℝ) / 1000 := by simp [s0]
  have ex0 : ((d.x0 : ℚ) : ℝ) = (d.kx0 : ℝ) / 1000 := by simp [x0]
  have ex1 : ((d.x1 : ℚ) : ℝ) = (d.kx1 : ℝ) / 1000 := by simp [x1]
  have eF : ((d.Fl0 : ℚ) : ℝ) = ((rowF d.k0).Fl : ℝ) / 10 ^ 14 := by simp [Fl0, Qs]
  have eU0 : ((d.Fu0 : ℚ) : ℝ) = ((rowF d.kx0).Fu : ℝ) / 10 ^ 14 := by simp [Fu0, Qs]
  have eU1 : ((d.Fu1 : ℚ) : ℝ) = ((rowF d.kx1).Fu : ℝ) / 10 ^ 14 := by simp [Fu1, Qs]
  have hpos : (0 : ℝ) < (d.k0 : ℝ) / 1000 := by
    have : (0 : ℝ) < d.k0 := by exact_mod_cast (by omega : 0 < d.k0)
    positivity
  rw [es0, ex0, ex1, eF, eU0, eU1]
  refine ⟨r0.1, ?_, ?_, rx0.2.1, rx1.2.1⟩
  · simp only [dl]
    split_ifs with h3
    · have hs3 : (d.k0 : ℝ) / 1000 ≤ 3 := by
        rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : d.k0 ≤ 3000)
      rw [vf_eq_zero (by linarith), vF_eq_inv hs3]
      have : ((-1 / d.s0 ^ 2 : ℚ) : ℝ) = -1 / ((d.k0 : ℝ) / 1000) ^ 2 := by push_cast; rw [es0]
      rw [this]; field_simp; ring_nf; exact le_refl _
    · have r1 := rowF_ok (k := d.k0 - 1000) (by omega) (by omega)
      simp only [PRow.ok, Nat.cast_ofNat, Nat.cast_pow] at r1
      have e : ((d.k0 - 1000 : ℕ) : ℝ) / 1000 = (d.k0 : ℝ) / 1000 - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e] at r1
      have : ((((rowF (d.k0 - 1000)).fl : ℚ) / Qs - ((rowF d.k0).Fu : ℚ) / Qs) / d.s0 : ℚ) =
          (((((rowF (d.k0 - 1000)).fl : ℝ) / 10 ^ 14 - ((rowF d.k0).Fu : ℝ) / 10 ^ 14) /
            ((d.k0 : ℝ) / 1000)) : ℝ) := by push_cast [Qs]; rw [es0]
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith [r1.2.2.1, r0.2.1]) hpos.le
  · simp only [du]
    split_ifs with h3
    · have hs3 : (d.k0 : ℝ) / 1000 ≤ 3 := by
        rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : d.k0 ≤ 3000)
      rw [vf_eq_zero (by linarith), vF_eq_inv hs3]
      have : ((-1 / d.s0 ^ 2 : ℚ) : ℝ) = -1 / ((d.k0 : ℝ) / 1000) ^ 2 := by push_cast; rw [es0]
      rw [this]; field_simp; ring_nf; exact le_refl _
    · have r1 := rowF_ok (k := d.k0 - 1000) (by omega) (by omega)
      simp only [PRow.ok, Nat.cast_ofNat, Nat.cast_pow] at r1
      have e : ((d.k0 - 1000 : ℕ) : ℝ) / 1000 = (d.k0 : ℝ) / 1000 - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e] at r1
      have : ((((rowF (d.k0 - 1000)).fu : ℚ) / Qs - ((rowF d.k0).Fl : ℚ) / Qs) / d.s0 : ℚ) =
          (((((rowF (d.k0 - 1000)).fu : ℝ) / 10 ^ 14 - ((rowF d.k0).Fl : ℝ) / 10 ^ 14) /
            ((d.k0 : ℝ) / 1000)) : ℝ) := by push_cast [Qs]; rw [es0]
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith [r1.2.2.2, r0.1]) hpos.le

theorem okQ_parts {B : Bx} {d : G4Leaf} (h : okQ B d = true) :
    validB B d = true ∧ capPieces.all (fun p => p.upOK d.ell B) = true ∧ 1000 ≤ d.kX ∧
      1000 < d.k0 ∧ d.k0 ≤ 12000 ∧ 1000 ≤ d.kx0 ∧ d.kx0 < d.kx1 ∧ d.kx1 ≤ 12000 ∧
      0 ≤ (d.al.sub ⟨0, 0, 0, 0, d.Xm⟩).low B ∧ 0 ≤ (d.be.sub ⟨0, 0, 0, 0, d.x0⟩).low B ∧
      0 ≤ ((⟨0, 0, 0, 0, d.x1⟩ : A4).sub d.be).low B ∧ 0 ≤ logLo B.l0 B.h0 d.nlog ∧
      0 ≤ logLo B.l1 B.h1 d.nlog ∧ 0 ≤ logLo B.l2 B.h2 d.nlog ∧ d.vP.lowOK d.lamA B = true := by
  unfold okQ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem ev_t3 (q : ℚ) (t : Fin 4 → ℝ) : (⟨0, 0, 0, 0, q⟩ : A4).ev t = q * t 3 := by
  simp [A4.ev]

theorem sumS_ev (t : Fin 4 → ℝ) : sumS.ev t = t 0 + t 1 + t 2 + t 3 := by
  simp [sumS, A4.ev]

theorem smul_ev (q : ℚ) (a : A4) (t : Fin 4 → ℝ) : (smul q a).ev t = q * a.ev t := by
  simp only [smul, A4.ev]; push_cast; ring

/-- Pointwise minorant of the `G₄` integrand on a leaf cell. -/
theorem leaf_pointwise {B : Bx} {d : G4Leaf} (hok : okQ B d = true) {g : FourthMark}
    {t : Fin 4 → ℝ} (ht : t ∈ B.cell)
    (hT4 : vCap (∑ i ∈ Finset.univ.filter (fun i => d.inI i = true), t i) ≤ g.T4 t) :
    psiG (d.Kc d.gam) d.gam.k d.gam.x0 d.gam.x1 d.gam.x2 t ≤ G4int vF g t := by
  obtain ⟨hv, hup, hkX, hk0, hk0', hkx0, hkx01, hkx1, hXm, hx0, hx1, -, -, -, hlw⟩ := okQ_parts hok
  have hlam : d.lamA.ev t ≤ g.T4 t := by
    have := Piece.lowOK_sound hlw (Bx.mem_of_cell ht)
    have e : d.vP.val t = vCap (∑ i ∈ Finset.univ.filter (fun i => d.inI i = true), t i) :=
      vCap_sI d t
    linarith
  have hval := validB_sound hv
  have hm := Bx.mem_of_cell ht
  have hIcc : t ∈ Set.Icc B.loR B.hiR := FourthBox.cell_subset_Icc (fbox B d) ht
  obtain ⟨-, -, -, -, -, -, -, -, hall⟩ := hval
  obtain ⟨hLT, -, -⟩ := hall t hIcc
  simp only [fbox] at hLT
  have hmq := mq_pos
  obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩ := hm
  have hc := ht 3 trivial; have hc2 := ht 2 trivial
  simp [Bx.loR, Bx.hiR] at hc hc2
  have hv' := validB_sound hv
  have c6 : (B.h3 : ℝ) ≤ B.l2 := hv'.2.2.2.1
  have hl3 : (0 : ℝ) < B.l3 := hv'.2.1
  have t3pos : 0 < t 3 := hl3.trans hc.1
  have t23 : t 3 < t 2 := by
    linarith [hc.2, hc2.1]
  set S := t 0 + t 1 + t 2 + t 3 with hS
  have ht0 : t 0 ≤ μU := by
    have := hv'.2.2.2.2.2.2.1; simp [fbox, Bx.hiR, μU] at this; simp only [μU]
    linarith
  have hT : T3Cap (t 0) (t 1) (t 2) = VCap (t 0) (t 1) (t 2) := by simp [T3Cap, ht0]
  have hTl : T3Cap (t 0) (t 1) (t 2) ≤ d.ell.ev t := by
    rw [hT]; exact VCap_le_of_all hup ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩
  have hB3 : 1 ≤ (T3Cap (t 0) (t 1) (t 2) - S) / t 3 := by
    rw [le_div_iff₀ t3pos]
    linarith
  have mem : B.Mem t := ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩
  have eX := A4.le_of_low mem (a := ⟨0, 0, 0, 0, d.Xm⟩) (b := d.al)
    (by simpa [A4.sub] using hXm)
  have eY0 := A4.le_of_low mem (a := ⟨0, 0, 0, 0, d.x0⟩) (b := d.be)
    (by simpa [A4.sub] using hx0)
  have eY1 := A4.le_of_low mem (a := d.be) (b := ⟨0, 0, 0, 0, d.x1⟩) hx1
  rw [ev_t3] at eX eY0 eY1
  have eal : d.al.ev t = d.ell.ev t - S := by simp [al, sumS_ev, hS]
  have ebe : d.be.ev t = d.lamA.ev t - S := by simp [be, sumS_ev, hS]
  rw [eal] at eX; rw [ebe] at eY0 eY1
  obtain ⟨f1, f2, f3, f4, f5⟩ := table_facts hk0 hk0' hkx0 hkx1 hkx01
  have hXm1 : (1 : ℝ) ≤ d.Xm := by
    simp only [Xm]; push_cast; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1000 ≤ d.kX)
  have hs01 : (1 : ℝ) < d.s0 := by
    simp only [s0]; push_cast; rw [lt_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1000 < d.k0)
  have hx01' : (1 : ℝ) ≤ d.x0 := by
    simp only [x0]; push_cast; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast hkx0
  have hx0x1 : (d.x0 : ℝ) < d.x1 := by
    simp only [x0, x1]; push_cast
    exact div_lt_div_of_pos_right (by exact_mod_cast hkx01) (by norm_num)
  have key := g4_num_ge (T3 := T3Cap (t 0) (t 1) (t 2)) (T4 := g.T4 t) (S := S) (l := d.ell.ev t)
    (lam := d.lamA.ev t) t3pos hTl hlam hB3 hXm1 hs01
    (by rw [le_div_iff₀ t3pos]; linarith) hx01' hx0x1
    (by rw [le_div_iff₀ t3pos]; linarith) (by rw [div_le_iff₀ t3pos]; linarith) f1 f2 f3 f4 f5
  have c7 : (B.h2 : ℝ) ≤ B.l1 := hv'.2.2.2.2.1
  have c8 : (B.h1 : ℝ) ≤ B.l0 := hv'.2.2.2.2.2.1
  have hden : 0 < t 0 * t 1 * t 2 * t 3 ^ 2 := by
    have : 0 < t 2 := by linarith
    have : 0 < t 1 := by linarith
    have : 0 < t 0 := by linarith
    positivity
  have hgam : d.gam.ev t = d.dl * (d.ell.ev t - S) - d.mu * (d.lamA.ev t - S) := by
    simp only [gam, A4.ev_sub, smul_ev, eal, ebe]
  have hpsi : psiG (d.Kc d.gam) d.gam.k d.gam.x0 d.gam.x1 d.gam.x2 t =
      ((d.Fl0 : ℝ) - (d.du - d.dl) * max 0 ((d.s0 : ℝ) - d.Xm) +
        d.dl * ((d.ell.ev t - S) / t 3 - d.s0) -
        (d.Fu0 + (d.Fu1 - d.Fu0) / (d.x1 - d.x0) * ((d.lamA.ev t - S) / t 3 - d.x0))) /
        (t 0 * t 1 * t 2 * t 3 ^ 2) := by
    simp only [psiG]
    congr 1
    have e1 : (d.gam.k : ℝ) + d.gam.x0 * t 0 + d.gam.x1 * t 1 + d.gam.x2 * t 2 =
        d.gam.ev t - d.gam.x3 * t 3 := by simp only [A4.ev]; ring
    rw [e1, hgam]
    simp only [Kc, mu]
    push_cast
    field_simp
    ring
  rw [hpsi]
  unfold G4int
  rw [← hS]
  exact div_le_div_of_nonneg_right key hden.le

theorem mono_le {C lo hi : ℚ} {P : ℝ} (hlo : (lo : ℝ) ≤ P) (hhi : P ≤ hi) :
    ((mono C lo hi : ℚ) : ℝ) ≤ C * P := by
  unfold mono
  split_ifs with hC
  · push_cast; exact mul_le_mul_of_nonneg_left hlo (by exact_mod_cast hC)
  · push_cast
    have : (C : ℝ) < 0 := by exact_mod_cast not_le.mp hC
    nlinarith

theorem prod2_bounds {a b x y A Bb : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ x) (hy : b ≤ y)
    (hX : x ≤ A) (hY : y ≤ Bb) : a * b ≤ x * y ∧ x * y ≤ A * Bb :=
  ⟨mul_le_mul hx hy hb (ha.trans hx), mul_le_mul hX hY (hb.trans hy) ((ha.trans hx).trans hX)⟩

theorem prod3_bounds {a b c x y z A Bb C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : a ≤ x)
    (hy : b ≤ y) (hz : c ≤ z) (hX : x ≤ A) (hY : y ≤ Bb) (hZ : z ≤ C) :
    a * b * c ≤ x * y * z ∧ x * y * z ≤ A * Bb * C := by
  obtain ⟨p1, p2⟩ := prod2_bounds ha hb hx hy hX hY
  exact prod2_bounds (mul_nonneg ha hb) hc p1 hz p2 hZ

theorem valF_le {B : Bx} (hb : B.Pos) {n : ℕ} (ha0 : 0 ≤ logLo B.l0 B.h0 n)
    (ha1 : 0 ≤ logLo B.l1 B.h1 n) (ha2 : 0 ≤ logLo B.l2 B.h2 n) (K : ℚ) (γ : A4) :
    ((valF B n K γ : ℚ) : ℝ) ≤ ∫ t in B.cell, psiG K γ.k γ.x0 γ.x1 γ.x2 t := by
  rw [setIntegral_psiG hb]
  obtain ⟨p0, p1, p2, p3, q0, q1, q2, q3⟩ := hb
  obtain ⟨l0, u0⟩ := log_div_bounds p0 q0 n
  obtain ⟨l1, u1⟩ := log_div_bounds p1 q1 n
  obtain ⟨l2, u2⟩ := log_div_bounds p2 q2 n
  have z0 : (0 : ℝ) ≤ logLo B.l0 B.h0 n := by exact_mod_cast ha0
  have z1 : (0 : ℝ) ≤ logLo B.l1 B.h1 n := by exact_mod_cast ha1
  have z2 : (0 : ℝ) ≤ logLo B.l2 B.h2 n := by exact_mod_cast ha2
  set L0 := Real.log ((B.h0 : ℝ) / B.l0)
  set L1 := Real.log ((B.h1 : ℝ) / B.l1)
  set L2 := Real.log ((B.h2 : ℝ) / B.l2)
  have m3 := mono_le (C := K * (1 / B.l3 - 1 / B.h3) + (1 / B.l3 ^ 2 - 1 / B.h3 ^ 2) / 2 * γ.k)
    (P := L0 * L1 * L2) (lo := logLo B.l0 B.h0 n * logLo B.l1 B.h1 n * logLo B.l2 B.h2 n)
    (hi := logHi B.l0 B.h0 n * logHi B.l1 B.h1 n * logHi B.l2 B.h2 n)
    (by push_cast; exact (prod3_bounds z0 z1 z2 l0 l1 l2 u0 u1 u2).1)
    (by push_cast; exact (prod3_bounds z0 z1 z2 l0 l1 l2 u0 u1 u2).2)
  have m0 := mono_le (C := (1 / B.l3 ^ 2 - 1 / B.h3 ^ 2) / 2 * γ.x0 * (B.h0 - B.l0))
    (P := L1 * L2) (lo := logLo B.l1 B.h1 n * logLo B.l2 B.h2 n)
    (hi := logHi B.l1 B.h1 n * logHi B.l2 B.h2 n)
    (by push_cast; exact (prod2_bounds z1 z2 l1 l2 u1 u2).1)
    (by push_cast; exact (prod2_bounds z1 z2 l1 l2 u1 u2).2)
  have m1 := mono_le (C := (1 / B.l3 ^ 2 - 1 / B.h3 ^ 2) / 2 * γ.x1 * (B.h1 - B.l1))
    (P := L0 * L2) (lo := logLo B.l0 B.h0 n * logLo B.l2 B.h2 n)
    (hi := logHi B.l0 B.h0 n * logHi B.l2 B.h2 n)
    (by push_cast; exact (prod2_bounds z0 z2 l0 l2 u0 u2).1)
    (by push_cast; exact (prod2_bounds z0 z2 l0 l2 u0 u2).2)
  have m2 := mono_le (C := (1 / B.l3 ^ 2 - 1 / B.h3 ^ 2) / 2 * γ.x2 * (B.h2 - B.l2))
    (P := L0 * L1) (lo := logLo B.l0 B.h0 n * logLo B.l1 B.h1 n)
    (hi := logHi B.l0 B.h0 n * logHi B.l1 B.h1 n)
    (by push_cast; exact (prod2_bounds z0 z1 l0 l1 u0 u1).1)
    (by push_cast; exact (prod2_bounds z0 z1 l0 l1 u0 u1).2)
  simp only [valF]
  push_cast at m3 m0 m1 m2 ⊢
  nlinarith [m3, m0, m1, m2]

theorem pos_of_validB {B : Bx} {d : G4Leaf} (h : validB B d = true) : B.Pos := by
  unfold validB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨by linarith, by linarith, by linarith, h1, h2.le, h3.le, h4.le, h5.le⟩

theorem integrableOn_psiG {B : Bx} (hb : B.Pos) (K g0 g1 g2 g3 : ℝ) :
    IntegrableOn (psiG K g0 g1 g2 g3) B.cell := by
  obtain ⟨p0, p1, p2, p3, -, -, -, -⟩ := hb
  have hsub : B.cell ⊆ Set.Icc B.loR B.hiR := fun t ht =>
    ⟨fun i => (ht i trivial).1.le, fun i => (ht i trivial).2.le⟩
  refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set hsub
  have pos : ∀ t ∈ Set.Icc B.loR B.hiR, ∀ i, (0 : ℝ) < t i := by
    intro t ht i
    have := ht.1 i
    fin_cases i <;> simp [Bx.loR] at this <;>
      [exact lt_of_lt_of_le (by exact_mod_cast p0) this;
       exact lt_of_lt_of_le (by exact_mod_cast p1) this;
       exact lt_of_lt_of_le (by exact_mod_cast p2) this;
       exact lt_of_lt_of_le (by exact_mod_cast p3) this]
  unfold psiG
  refine ContinuousOn.div ?_ ?_ ?_
  · refine continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    exact fun t ht => (pos t ht 3).ne'
  · fun_prop
  · intro t ht
    have := pos t ht 0; have := pos t ht 1; have := pos t ht 2; have := pos t ht 3
    positivity

/-- **Leaf soundness**: the certified value is a lower bound of the gain integral on the cell. -/
theorem leaf_integral {B : Bx} {d : G4Leaf} (hok : okQ B d = true) {g : FourthMark}
    (hT4 : ∀ t ∈ B.cell,
      vCap (∑ i ∈ Finset.univ.filter (fun i => d.inI i = true), t i) ≤ g.T4 t) (hint : IntegrableOn (G4int vF g) B.cell) :
    ((valQ B d : ℚ) : ℝ) ≤ ∫ t in B.cell, G4int vF g t := by
  obtain ⟨hv, -, -, -, -, -, -, -, -, -, -, ha0, ha1, ha2, -⟩ := okQ_parts hok
  have hb := pos_of_validB hv
  refine (valF_le hb ha0 ha1 ha2 _ _).trans ?_
  exact setIntegral_mono_on (integrableOn_psiG hb _ _ _ _ _) hint (Bx.cell_measurable B)
    fun t ht => leaf_pointwise hok ht (hT4 t ht)

end G4Leaf

end Goldbach1745928.V7.Upper.Num

