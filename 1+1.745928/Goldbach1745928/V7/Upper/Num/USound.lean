import Goldbach1745928.V7.Upper.Num.UPw
import Goldbach1745928.V7.Upper.Num.UDiag

/-! # Soundness of one `U` leaf: `∫⁻_{B ∩ D} hU ≤ val` -/

namespace Goldbach1745928.V7.Upper.Num

open Set MeasureTheory ENNReal Sieve

theorem vCap_le_c (s : ℝ) : vCap s ≤ 153 / 256 := by
  unfold vCap
  rcases le_or_gt s (25 / 128) with h | h
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  · exact (min_le_right _ _).trans (by linarith)

theorem psiCap_le {a b c : ℝ} (ha : a ≤ c) (hc : 0 ≤ c) : psiCap a b ≤ c := by
  unfold psiCap; split_ifs
  · exact ha
  · exact hc

theorem VCap_le_c {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : VCap x y z ≤ 153 / 256 := by
  have hv := vCap_le_c
  have hw : ∀ a b c, 0 ≤ c → wCap a b c ≤ 153 / 256 := fun a b c hc =>
    psiCap_le ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))) (by norm_num)
  unfold VCap
  refine max_le (max_le (max_le (hv _) (hv _)) (max_le (hv _) (hv _)))
    (max_le (max_le (hw _ _ _ hz) (hw _ _ _ hy)) (max_le (psiCap_le (hv _) (by norm_num))
      (psiCap_le (hv _) (by norm_num))))

theorem T3Cap_lt_Θ {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : T3Cap x y z < ΘU := by
  have : T3Cap x y z ≤ 153 / 256 := by
    unfold T3Cap; split_ifs
    · exact VCap_le_c hy hz
    · exact vCap_le_c _
  simp only [ΘU]; linarith

theorem num_nonneg (t : Fin 3 → ℝ) (hy : 0 ≤ t 1) (hz : 0 < t 2) :
    0 ≤ vf ((ΘU - (t 0 + t 1 + t 2)) / t 2) -
      vf ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2) :=
  sub_nonneg.2 (vf_mono (div_le_div_of_nonneg_right (by linarith [T3Cap_lt_Θ (x := t 0) hy hz.le])
    hz.le))

theorem hU_nonneg {t : Fin 3 → ℝ} (h0 : 0 < t 0) (h1 : 0 < t 1) (h2 : 0 < t 2) : 0 ≤ hU t :=
  div_nonneg (num_nonneg t h1.le h2) (by positivity)

theorem pos_of_mem {B : B3} (hb : B.Pos) {t : Fin 3 → ℝ} (ht : B.Mem t) :
    0 < t 0 ∧ 0 < t 1 ∧ 0 < t 2 := by
  obtain ⟨p0, p1, p2, -⟩ := hb
  exact ⟨lt_of_lt_of_le (by exact_mod_cast p0) ht.1, lt_of_lt_of_le (by exact_mod_cast p1) ht.2.2.1,
    lt_of_lt_of_le (by exact_mod_cast p2) ht.2.2.2.2.1⟩

/-- A constant numerator bound gives `hU ≤ c w`. -/
theorem hU_le_const {t : Fin 3 → ℝ} {c : ℝ} (h0 : 0 < t 0) (h1 : 0 < t 1) (h2 : 0 < t 2)
    (hc : vf ((ΘU - (t 0 + t 1 + t 2)) / t 2) -
      vf ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2) ≤ c) : hU t ≤ c * wU t := by
  unfold hU wU
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right hc (by positivity)

namespace ULeaf

theorem monoU_le {C lo hi : ℚ} {P : ℝ} (hlo : (lo : ℝ) ≤ P) (hhi : P ≤ hi) :
    (C : ℝ) * P ≤ ((monoU C lo hi : ℚ) : ℝ) := by
  unfold monoU
  split_ifs with hC
  · push_cast; exact mul_le_mul_of_nonneg_left hhi (by exact_mod_cast hC)
  · push_cast
    have : (C : ℝ) < 0 := by exact_mod_cast not_le.mp hC
    nlinarith

theorem valAff_ge {B : B3} (hb : B.Pos) {n : ℕ} (ha0 : 0 ≤ logLo B.l0 B.h0 n)
    (ha1 : 0 ≤ logLo B.l1 B.h1 n) (K g0 g1 g2 : ℚ) :
    ∫ t in B.cell, psiU K g0 g1 g2 t ≤ ((valAff B n K g0 g1 g2 : ℚ) : ℝ) := by
  rw [setIntegral_psiU hb]
  obtain ⟨p0, p1, -, q0, q1, -⟩ := hb
  obtain ⟨l0, u0⟩ := log_div_bounds p0 q0 n
  obtain ⟨l1, u1⟩ := log_div_bounds p1 q1 n
  have z0 : (0 : ℝ) ≤ logLo B.l0 B.h0 n := by exact_mod_cast ha0
  have z1 : (0 : ℝ) ≤ logLo B.l1 B.h1 n := by exact_mod_cast ha1
  set L0 := Real.log ((B.h0 : ℝ) / B.l0)
  set L1 := Real.log ((B.h1 : ℝ) / B.l1)
  have m2 := monoU_le (C := K * (1 / B.l2 - 1 / B.h2) + (1 / B.l2 ^ 2 - 1 / B.h2 ^ 2) / 2 * g0)
    (P := L0 * L1) (lo := logLo B.l0 B.h0 n * logLo B.l1 B.h1 n)
    (hi := logHi B.l0 B.h0 n * logHi B.l1 B.h1 n)
    (by push_cast; exact (G4Leaf.prod2_bounds z0 z1 l0 l1 u0 u1).1)
    (by push_cast; exact (G4Leaf.prod2_bounds z0 z1 l0 l1 u0 u1).2)
  have m0 := monoU_le (C := (1 / B.l2 ^ 2 - 1 / B.h2 ^ 2) / 2 * g1 * (B.h0 - B.l0))
    (P := L1) (lo := logLo B.l1 B.h1 n) (hi := logHi B.l1 B.h1 n) l1 u1
  have m1 := monoU_le (C := (1 / B.l2 ^ 2 - 1 / B.h2 ^ 2) / 2 * g2 * (B.h1 - B.l1))
    (P := L0) (lo := logLo B.l0 B.h0 n) (hi := logHi B.l0 B.h0 n) l0 u0
  simp only [valAff]
  push_cast at m2 m0 m1 ⊢
  nlinarith [m2, m0, m1]

theorem aff_eq (B : B3) (d : ULeaf) (t : Fin 3 → ℝ) (hz : t 2 ≠ 0) :
    (pa B d : ℝ) + (ma B d : ℝ) * ((ΘU - (t 0 + t 1 + t 2)) / t 2 - Amin B) -
        ((d.flp : ℝ) + (d.sig : ℝ) * ((d.ell.ev (emb t) - (t 0 + t 1 + t 2)) / t 2 - d.p)) =
      (Kc B d : ℝ) + ((g0 B d : ℝ) + (g1 B d : ℝ) * t 0 + (g2 B d : ℝ) * t 1) / t 2 := by
  rw [A4.ev_emb]
  simp only [Kc, g0, g1, g2, cB, ΘQ, ΘU]
  push_cast
  field_simp
  ring

theorem hU_le_psiU {B : B3} {d : ULeaf} (hA : okA B d = true) (hB : okB B d = true)
    (hT : lowT B d = true) (hb : B.Pos) {t : Fin 3 → ℝ} (ht : B.Mem t) :
    hU t ≤ psiU (Kc B d) (g0 B d) (g1 B d) (g2 B d) t := by
  obtain ⟨h0, h1, h2⟩ := pos_of_mem hb ht
  have hl : (0 : ℝ) < B.l2 := by exact_mod_cast hb.2.2.1
  have e := num_le hA hB hT hl ht
  rw [aff_eq B d t h2.ne'] at e
  exact div_le_div_of_nonneg_right e (by positivity)

/-- The part of the box that carries the mass, by `kind`. -/
def Sk (B : B3) (d : ULeaf) : Set (Fin 3 → ℝ) :=
  if d.kind = 0 then B.box else if d.kind = 2 then B.box ∩ {t | t 2 < t 1}
  else B.box ∩ {t | t 1 < t 0}

theorem sub_Sk (B : B3) (d : ULeaf) : B.box ∩ threeMarkDomain ⊆ Sk B d := by
  intro t ⟨hb, hD⟩
  obtain ⟨-, h21, h10, -⟩ := hD
  unfold Sk; split_ifs
  · exact hb
  · exact ⟨hb, h21⟩
  · exact ⟨hb, h10⟩

theorem half_le {X : ℝ≥0∞} {M : ℝ} (h : 2 * X ≤ ENNReal.ofReal M) : X ≤ ENNReal.ofReal (M / 2) := by
  have e : ENNReal.ofReal M = 2 * ENNReal.ofReal (M / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
  rw [e] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h

theorem box_iff (B : B3) (t : Fin 3 → ℝ) : t ∈ B.box ↔ B.Mem t :=
  ⟨B3.mem_of_box, B3.mem_box⟩

theorem swap01_box {B : B3} (h0 : B.l0 = B.l1) (h1 : B.h0 = B.h1) (t : Fin 3 → ℝ) :
    swapE 0 1 t ∈ B.box ↔ t ∈ B.box := by
  simp only [box_iff, B3.Mem, swapE_apply]
  simp [Equiv.swap_apply_of_ne_of_ne, h0, h1]
  tauto

theorem swap12_box {B : B3} (h0 : B.l1 = B.l2) (h1 : B.h1 = B.h2) (t : Fin 3 → ℝ) :
    swapE 1 2 t ∈ B.box ↔ t ∈ B.box := by
  simp only [box_iff, B3.Mem, swapE_apply]
  simp [Equiv.swap_apply_of_ne_of_ne, h0, h1]
  tauto

theorem massQ_ge {B : B3} (hb : B.Pos) {n : ℕ} :
    Real.log ((B.h0 : ℝ) / B.l0) * Real.log ((B.h1 : ℝ) / B.l1) * (1 / (B.l2 : ℝ) - 1 / B.h2) ≤
      ((logHi B.l0 B.h0 n * logHi B.l1 B.h1 n * (1 / B.l2 - 1 / B.h2) : ℚ) : ℝ) := by
  obtain ⟨p0, p1, p2, q0, q1, q2⟩ := hb
  obtain ⟨-, u0⟩ := log_div_bounds p0 q0 n
  obtain ⟨-, u1⟩ := log_div_bounds p1 q1 n
  have r0 : (0 : ℝ) < B.l0 := by exact_mod_cast p0
  have r1 : (0 : ℝ) < B.l1 := by exact_mod_cast p1
  have r2 : (0 : ℝ) < B.l2 := by exact_mod_cast p2
  have s0 : (B.l0 : ℝ) ≤ B.h0 := by exact_mod_cast q0
  have s1 : (B.l1 : ℝ) ≤ B.h1 := by exact_mod_cast q1
  have s2 : (B.l2 : ℝ) ≤ B.h2 := by exact_mod_cast q2
  have L0 : 0 ≤ Real.log ((B.h0 : ℝ) / B.l0) := Real.log_nonneg (by rw [le_div_iff₀ r0]; linarith)
  have L1 : 0 ≤ Real.log ((B.h1 : ℝ) / B.l1) := Real.log_nonneg (by rw [le_div_iff₀ r1]; linarith)
  have J : 0 ≤ 1 / (B.l2 : ℝ) - 1 / B.h2 := sub_nonneg.2 (one_div_le_one_div_of_le r2 s2)
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul u0 u1 L1 (L0.trans u0)) J

theorem mass_le {B : B3} {d : ULeaf} (h : boxOK B d = true) :
    ∫⁻ t in Sk B d, ENNReal.ofReal (wU t) ≤ ENNReal.ofReal (massU B d) := by
  obtain ⟨hb, -, -, hk⟩ := pos_of_boxOK h
  have hM := massQ_ge hb (n := d.nlog)
  have hbox := lintegral_wU_box hb
  set M := Real.log ((B.h0 : ℝ) / B.l0) * Real.log ((B.h1 : ℝ) / B.l1) * (1 / (B.l2 : ℝ) - 1 / B.h2)
  have hbm := B3.box_measurable B
  unfold Sk massU kindOK at *
  by_cases k0 : d.kind = 0
  · simp only [k0, if_true] at *
    rw [hbox]; exact ENNReal.ofReal_le_ofReal hM
  by_cases k2 : d.kind = 2
  · simp only [k2, if_true, if_false, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num,
      Bool.and_eq_true, decide_eq_true_eq] at *
    obtain ⟨e1, e2⟩ := hk
    have hr : (1 : ℝ) ≤ B.h1 / B.l1 := by
      rw [le_div_iff₀ (by exact_mod_cast hb.2.1)]; simpa using (by exact_mod_cast hb.2.2.2.2.1 :
        (B.l1 : ℝ) ≤ B.h1)
    have key := two_mul_setLIntegral_le (i := 1) (j := 2) (S := B.box ∩ {t | t 2 < t 1})
      (S' := B.box ∩ {t | t 1 < t 2}) (Bx := B.box) (w := wU) (r := B.h1 / B.l1)
      (by ext t; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, swap12_box e1 e2,
            swapE_apply]; simp [Equiv.swap_apply_left, Equiv.swap_apply_right])
      (hbm.inter (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 2)))
      (by
        rw [Set.disjoint_left]; intro t ⟨_, h1⟩ ⟨_, h2⟩
        simp only [mem_ofPred_eq] at h1 h2; linarith)
      (Set.union_subset inter_subset_left inter_subset_left)
      (by
        intro t ⟨ht, h21⟩
        have hm := B3.mem_of_box ht
        obtain ⟨t0, t1, t2⟩ := pos_of_mem hb hm
        simp only [mem_ofPred_eq] at h21
        simp only [wU, swapE_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide)
            (show (0 : Fin 3) ≠ 2 by decide)]
        have hy : t 1 ≤ B.h1 := hm.2.2.2.1
        have hz : (B.l1 : ℝ) ≤ t 2 := by rw [e1]; exact hm.2.2.2.2.1
        have hl1 : (0 : ℝ) < B.l1 := by exact_mod_cast hb.2.1
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have k1 : (B.l1 : ℝ) * t 1 ≤ B.h1 * t 2 := by nlinarith
        have k2 : 0 ≤ t 0 * t 1 * t 2 := by positivity
        have := mul_le_mul_of_nonneg_left k1 k2
        nlinarith)
      hr (hbm.inter (measurableSet_lt (measurable_pi_apply 2) (measurable_pi_apply 1)))
    rw [hbox, ← ENNReal.ofReal_mul (by linarith)] at key
    refine (half_le key).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast at hM ⊢
    have : (B.h1 : ℝ) / B.l1 * M ≤ B.h1 / B.l1 * ((logHi B.l0 B.h0 d.nlog : ℝ) * (logHi B.l1 B.h1 d.nlog : ℝ) * (1 / (B.l2 : ℝ) - 1 / B.h2)) := mul_le_mul_of_nonneg_left hM (by linarith)
    linarith
  · simp only [k0, k2, if_false] at *
    have hk' : B.l0 = B.l1 ∧ B.h0 = B.h1 := by
      split_ifs at hk <;> simp_all
    obtain ⟨e1, e2⟩ := hk'
    have key := two_mul_setLIntegral_le (i := 0) (j := 1) (S := B.box ∩ {t | t 1 < t 0})
      (S' := B.box ∩ {t | t 0 < t 1}) (Bx := B.box) (w := wU) (r := 1)
      (by ext t; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, swap01_box e1 e2,
            swapE_apply]; simp [Equiv.swap_apply_left, Equiv.swap_apply_right])
      (hbm.inter (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)))
      (by
        rw [Set.disjoint_left]; intro t ⟨_, h1⟩ ⟨_, h2⟩
        simp only [mem_ofPred_eq] at h1 h2; linarith)
      (Set.union_subset inter_subset_left inter_subset_left)
      (by
        intro t _
        simp only [wU, swapE_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
            (show (2 : Fin 3) ≠ 1 by decide), one_mul]
        rw [mul_comm (t 1) (t 0)])
      le_rfl (hbm.inter (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)))
    rw [hbox, ENNReal.ofReal_one, one_mul] at key
    refine (half_le key).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast at hM ⊢
    linarith

theorem Sk_measurable (B : B3) (d : ULeaf) : MeasurableSet (Sk B d) := by
  unfold Sk; split_ifs
  · exact B3.box_measurable B
  · exact (B3.box_measurable B).inter (measurableSet_lt (measurable_pi_apply 2) (measurable_pi_apply 1))
  · exact (B3.box_measurable B).inter (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0))

theorem Sk_sub (B : B3) (d : ULeaf) : Sk B d ⊆ B.box := by
  unfold Sk; split_ifs
  · exact le_rfl
  · exact inter_subset_left
  · exact inter_subset_left

theorem loR_mem {B : B3} (hb : B.Pos) : B.Mem B.loR := by
  obtain ⟨-, -, -, q0, q1, q2⟩ := hb
  simp only [B3.Mem, B3.loR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨le_rfl, by exact_mod_cast q0, le_rfl, by exact_mod_cast q1, le_rfl, by exact_mod_cast q2⟩

/-- The constant-bound case. -/
theorem const_case {B : B3} {d : ULeaf} (hbo : boxOK B d = true) {c : ℝ}
    (hc : ∀ t, B.Mem t → vf ((ΘU - (t 0 + t 1 + t 2)) / t 2) -
      vf ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2) ≤ c) :
    ∫⁻ t in B.box ∩ threeMarkDomain, ENNReal.ofReal (hU t) ≤ ENNReal.ofReal (c * massU B d) := by
  obtain ⟨hb, -, -, -⟩ := pos_of_boxOK hbo
  have hc0 : 0 ≤ c := by
    obtain ⟨-, h1, h2⟩ := pos_of_mem hb (loR_mem hb)
    exact (num_nonneg _ h1.le h2).trans (hc _ (loR_mem hb))
  calc ∫⁻ t in B.box ∩ threeMarkDomain, ENNReal.ofReal (hU t)
      ≤ ∫⁻ t in Sk B d, ENNReal.ofReal (hU t) := lintegral_mono_set (sub_Sk B d)
    _ ≤ ∫⁻ t in Sk B d, ENNReal.ofReal c * ENNReal.ofReal (wU t) := by
        refine setLIntegral_mono' (Sk_measurable B d) fun t ht => ?_
        have hm := B3.mem_of_box (Sk_sub B d ht)
        obtain ⟨h0, h1, h2⟩ := pos_of_mem hb hm
        rw [← ENNReal.ofReal_mul hc0]
        exact ENNReal.ofReal_le_ofReal (hU_le_const h0 h1 h2 (hc t hm))
    _ = ENNReal.ofReal c * ∫⁻ t in Sk B d, ENNReal.ofReal (wU t) :=
        lintegral_const_mul' _ _ ofReal_ne_top
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (massU B d) := by gcongr; exact mass_le hbo
    _ = ENNReal.ofReal (c * massU B d) := (ENNReal.ofReal_mul hc0).symm

theorem exp_neg_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (3 / 8 : ℝ) ^ n := by
  have h1 : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  rw [show -(n : ℝ) = n * (-1) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 n

theorem exp2_le : Real.exp 2 ≤ 739 / 100 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

theorem mode0_case {B : B3} {d : ULeaf} (hm : d.mode = 0) (hbo : boxOK B d = true) (hT : lowT B d = true)
    (hA : okA B d = true) (hB : okB B d = true) :
    ∫⁻ t in B.box ∩ threeMarkDomain, ENNReal.ofReal (hU t) ≤ ENNReal.ofReal (val B d) := by
  obtain ⟨hb, a0, a1, -⟩ := pos_of_boxOK hbo
  have hbm := B3.box_measurable B
  set ψ := psiU (Kc B d) (g0 B d) (g1 B d) (g2 B d)
  have hle : ∀ t ∈ B.box, hU t ≤ ψ t := fun t ht => hU_le_psiU hA hB hT hb (B3.mem_of_box ht)
  have hnn : ∀ t ∈ B.box, 0 ≤ ψ t := fun t ht => by
    obtain ⟨h0, h1, h2⟩ := pos_of_mem hb (B3.mem_of_box ht)
    exact (hU_nonneg h0 h1 h2).trans (hle t ht)
  have hint : IntegrableOn ψ B.box :=
    (integrableOn_psiU hb _ _ _ _).congr_set_ae (B3.cell_ae_eq_box B).symm
  calc ∫⁻ t in B.box ∩ threeMarkDomain, ENNReal.ofReal (hU t)
      ≤ ∫⁻ t in B.box, ENNReal.ofReal (hU t) := lintegral_mono_set inter_subset_left
    _ ≤ ∫⁻ t in B.box, ENNReal.ofReal (ψ t) :=
        setLIntegral_mono' hbm fun t ht => ENNReal.ofReal_le_ofReal (hle t ht)
    _ = ENNReal.ofReal (∫ t in B.box, ψ t) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_iff' hbm).2 (Filter.Eventually.of_forall hnn))]
    _ ≤ ENNReal.ofReal (val B d) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← setIntegral_congr_set (B3.cell_ae_eq_box B)]
        simp only [val, hm, if_true]
        exact valAff_ge hb a0 a1 _ _ _ _

theorem vf_nonneg' (x : ℝ) : 0 ≤ vf x := by
  rcases le_or_gt x 0 with h | h
  · rw [vf_eq_zero (by linarith)]
  · exact vf_nonneg h

theorem measurableSet_threeMarkDomain : MeasurableSet threeMarkDomain := by
  have m := fun i : Fin 3 => measurable_pi_apply (X := fun _ : Fin 3 => ℝ) i
  have : threeMarkDomain = {t : Fin 3 → ℝ | 0 < t 2} ∩ {t | t 2 < t 1} ∩ {t | t 1 < t 0} ∩
      {t | t 0 < ρU} := by
    ext t; simp [threeMarkDomain, and_assoc]
  rw [this]
  exact (((measurableSet_lt measurable_const (m 2)).inter (measurableSet_lt (m 2) (m 1))).inter
    (measurableSet_lt (m 1) (m 0))).inter (measurableSet_lt (m 0) measurable_const)

theorem chord_le_max {a b m lo hi x : ℝ} (hlh : lo < hi) (hm : m = (b - a) / (hi - lo))
    (h0 : lo ≤ x) (h1 : x ≤ hi) : a + m * (x - lo) ≤ max a b := by
  have hd : 0 < hi - lo := by linarith
  set θ := (x - lo) / (hi - lo)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have hθ1 : θ ≤ 1 := by rw [div_le_one hd]; linarith
  have e : a + m * (x - lo) = (1 - θ) * a + θ * b := by
    rw [hm]; simp only [θ]; field_simp; ring
  rw [e]
  nlinarith [le_max_left a b, le_max_right a b, mul_le_mul_of_nonneg_left (le_max_left a b)
    (by linarith : (0 : ℝ) ≤ 1 - θ), mul_le_mul_of_nonneg_left (le_max_right a b) hθ0]

theorem mode1_case {B : B3} {d : ULeaf} (hm : d.mode = 1) (hq : d.kq = 0) (hbo : boxOK B d = true)
    (hT : lowT B d = true) (hA : okA B d = true) (hB : okB B d = true) :
    ∫⁻ t in B.box ∩ threeMarkDomain, ENNReal.ofReal (hU t) ≤ ENNReal.ofReal (val B d) := by
  obtain ⟨hb, -, -, -⟩ := pos_of_boxOK hbo
  have hl : (0 : ℝ) < B.l2 := by exact_mod_cast hb.2.2.1
  have hsig : d.sig = 0 := by simp [sig, hq]
  have hab : ((Amin B : ℚ) : ℝ) < Amax B := by
    have := hA; unfold okA at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.2
  have hv : (val B d : ℝ) = ((max (pa B d) (pb B d) - d.flp : ℚ) : ℝ) * (massU B d : ℝ) := by
    simp [val, hm]
  rw [hv]
  refine const_case hbo fun t ht => ?_
  have e := num_le hA hB hT hl ht
  obtain ⟨a0, a1⟩ := A_range ht hl
  have e2 := chord_le_max (a := (pa B d : ℝ)) (b := (pb B d : ℝ)) (m := (ma B d : ℝ)) hab
    (by simp [ma]) a0 a1
  rw [hsig] at e
  push_cast at e ⊢
  linarith

theorem mode2_case {B : B3} {d : ULeaf} (hm : d.mode = 2) (hbo : boxOK B d = true)
    (hn1 : 1 ≤ d.n) (hn : (d.n : ℚ) ≤ Bmin B d) (hT : lowT B d = true) :
    ∫⁻ t in B.box ∩ threeMarkDomain, ENNReal.ofReal (hU t) ≤ ENNReal.ofReal (val B d) := by
  obtain ⟨hb, -, -, -⟩ := pos_of_boxOK hbo
  have hl : (0 : ℝ) < B.l2 := by exact_mod_cast hb.2.2.1
  have hv : (val B d : ℝ) = ((739 / 100 * (3 / 8) ^ d.n : ℚ) : ℝ) * (massU B d : ℝ) := by
    simp [val, hm]
  rw [hv]
  refine const_case hbo fun t ht => ?_
  obtain ⟨-, -, h2⟩ := pos_of_mem hb ht
  obtain ⟨b0, -⟩ := B_range d ht hl
  set X := (T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2
  have hX : (d.n : ℝ) ≤ X := by
    have : (d.ell.ev (emb t) - (t 0 + t 1 + t 2)) / t 2 ≤ X :=
      div_le_div_of_nonneg_right (by linarith [lowT_sound hT ht]) h2.le
    have hn' : ((d.n : ℚ) : ℝ) ≤ Bmin B d := by exact_mod_cast hn
    push_cast at hn'; linarith
  have hn1' : (1 : ℝ) ≤ d.n := by exact_mod_cast hn1
  have hA : vf ((ΘU - (t 0 + t 1 + t 2)) / t 2) ≤ 1 / normConst := by
    rcases le_or_gt 1 ((ΘU - (t 0 + t 1 + t 2)) / t 2) with h | h
    · exact vf_le_limit h
    · rw [vf_eq_zero (by linarith)]; exact (div_pos one_pos normConst_pos).le
  have hB := abs_vf_sub_limit_le (s := X) (by linarith)
  have hE : Real.exp (-X) ≤ Real.exp (-(d.n : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have h3 := exp_neg_le d.n
  have h4 := exp2_le
  have hp : (0 : ℝ) ≤ Real.exp (-X) := (Real.exp_pos _).le
  push_cast
  have := abs_le.mp hB
  have k : Real.exp 2 * Real.exp (-X) ≤ 739 / 100 * (3 / 8) ^ d.n :=
    mul_le_mul h4 (hE.trans h3) hp (by norm_num)
  linarith [this.1]

theorem mode3_case {B : B3} {d : ULeaf} (hm : d.mode = 3) (hbo : boxOK B d = true)
    (hA : Amax B ≤ 2) :
    ∫⁻ t in B.box ∩ threeMarkDomain, ENNReal.ofReal (hU t) ≤ ENNReal.ofReal (val B d) := by
  obtain ⟨hb, -, -, -⟩ := pos_of_boxOK hbo
  have hl : (0 : ℝ) < B.l2 := by exact_mod_cast hb.2.2.1
  have hv : val B d = 0 := by simp [val, hm]
  rw [hv]
  have : ∀ t ∈ B.box ∩ threeMarkDomain, ENNReal.ofReal (hU t) = 0 := by
    rintro t ⟨ht, -⟩
    have hm := B3.mem_of_box ht
    obtain ⟨h0, h1, h2⟩ := pos_of_mem hb hm
    obtain ⟨-, a1⟩ := A_range hm hl
    have hA' : ((Amax B : ℚ) : ℝ) ≤ 2 := by exact_mod_cast hA
    rw [ENNReal.ofReal_eq_zero]
    unfold hU
    rw [vf_eq_zero (by linarith)]
    have := vf_nonneg' ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [setLIntegral_congr_fun ((B3.box_measurable B).inter measurableSet_threeMarkDomain) this]
  simp

/-- **Leaf soundness.** -/
theorem leaf_le {B : B3} {d : ULeaf} (h : ok B d = true) :
    ∫⁻ t in B.box ∩ threeMarkDomain, ENNReal.ofReal (hU t) ≤ ENNReal.ofReal (val B d) := by
  unfold ok at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hbo, h⟩ := h
  by_cases m0 : d.mode = 0
  · simp only [m0, if_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact mode0_case m0 hbo h.1.1.2 h.1.2 h.2
  by_cases m1 : d.mode = 1
  · simp only [m1, if_true, Bool.and_eq_true, decide_eq_true_eq, one_ne_zero, if_false] at h
    exact mode1_case m1 h.1.1.1 hbo h.1.1.2 h.1.2 h.2
  by_cases m2 : d.mode = 2
  · simp only [m2, if_true, Bool.and_eq_true, decide_eq_true_eq, if_false,
      show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num] at h
    exact mode2_case m2 hbo h.1.1 h.1.2 h.2
  by_cases m3 : d.mode = 3
  · simp only [m3, if_true, decide_eq_true_eq, if_false, show (3 : ℕ) ≠ 0 by norm_num,
      show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num] at h
    exact mode3_case m3 hbo h
  simp [m0, m1, m2, m3] at h


end ULeaf

end Goldbach1745928.V7.Upper.Num
