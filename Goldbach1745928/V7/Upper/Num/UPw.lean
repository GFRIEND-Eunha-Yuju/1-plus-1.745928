import Goldbach1745928.V7.Upper.Num.UFacts

/-! # The pointwise bound of the `U` numerator on a leaf box -/

namespace Goldbach1745928.V7.Upper.Num

open Sieve

namespace ULeaf

theorem psiQ_cast (d : ULeaf) (x : ℚ) :
    ((d.psiQ x : ℚ) : ℝ) = max 0 (Ttan d.fu0 d.s0 d.dl d.du x) := by
  simp only [psiQ, TtanQ, Ttan]; push_cast; rfl

/-- Upper bound of `𝔣(A)` for `A ∈ [Amin, Amax]`. -/
theorem fA_le {B : B3} {d : ULeaf} (h : okA B d = true) {A : ℝ} (h0 : ((Amin B : ℚ) : ℝ) ≤ A)
    (h1 : A ≤ ((Amax B : ℚ) : ℝ)) :
    vf A ≤ (pa B d : ℝ) + (ma B d : ℝ) * (A - Amin B) := by
  unfold okA at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk1, hk2⟩, hdd⟩, hab⟩ := h
  obtain ⟨hs, hfu, hdl, hdu⟩ := tableA hk1 hk2
  have hdd' : (d.dl : ℝ) ≤ d.du := by exact_mod_cast hdd
  have hab' : ((Amin B : ℚ) : ℝ) < Amax B := by exact_mod_cast hab
  have e1 := vf_le_T (x := A) hs hfu hdl hdu
  have e2 := le_chord_of_convex (convexOn_maxT (fu0 := (d.fu0 : ℝ)) (s0 := (d.s0 : ℝ)) hdd')
    hab' h0 h1
  have : (pa B d : ℝ) + (ma B d : ℝ) * (A - Amin B) =
      max 0 (Ttan d.fu0 d.s0 d.dl d.du (Amin B)) +
        (max 0 (Ttan d.fu0 d.s0 d.dl d.du (Amax B)) - max 0 (Ttan d.fu0 d.s0 d.dl d.du (Amin B))) /
          ((Amax B : ℝ) - Amin B) * (A - Amin B) := by
    simp only [ma, pa, pb]; push_cast; rw [psiQ_cast, psiQ_cast]
  rw [this]; exact e1.trans e2

/-- Lower bound of `𝔣(X)` for `X ∈ [Bmin, Bmax]`. -/
theorem fB_ge {B : B3} {d : ULeaf} (h : okB B d = true) {X : ℝ} (h0 : ((Bmin B d : ℚ) : ℝ) ≤ X)
    (h1 : X ≤ ((Bmax B d : ℚ) : ℝ)) :
    (d.flp : ℝ) + (d.sig : ℝ) * (X - d.p) ≤ vf X := by
  unfold okB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp1, hp2⟩, hlow⟩, hq⟩ := h
  obtain ⟨hfl, hp⟩ := tableP hp1 hp2
  -- the constant part: `flp ≤ vf X` when `X ≥ p`, or `X < 2` with `flp ≤ 0`
  have hX : (d.p : ℝ) ≤ X ∨ (X < 2 ∧ (d.flp : ℝ) ≤ 0 ∧ (d.p : ℝ) = 2) := by
    rcases hlow with hl | ⟨hk, hf⟩
    · left; exact (by exact_mod_cast hl : ((d.p : ℚ) : ℝ) ≤ Bmin B d).trans h0
    · have hp2 : (d.p : ℝ) = 2 := by simp [p, hk]; norm_num
      rcases le_or_gt 2 X with h2 | h2
      · left; linarith
      · right; exact ⟨h2, by exact_mod_cast hf, hp2⟩
  rcases hq with hq0 | ⟨⟨⟨hpq, hq2⟩, hBq⟩, hsig⟩
  · have : d.sig = 0 := by simp [sig, hq0]
    rw [this]; push_cast; rw [zero_mul, add_zero]
    rcases hX with hX | ⟨h2, hf, -⟩
    · exact hfl.trans (vf_mono hX)
    · rw [vf_eq_zero h2.le]; exact hf
  · have hqn : d.kq ≠ 0 := by omega
    have hfq := tableQ (d := d) (by omega) hq2
    have hpq' : (d.p : ℝ) < d.q := by
      simp only [p, q]; push_cast
      exact div_lt_div_of_pos_right (by exact_mod_cast hpq) (by norm_num)
    have hs : (d.sig : ℝ) = ((d.flq : ℝ) - d.flp) / ((d.q : ℝ) - d.p) := by
      simp [sig, hqn]
    have hsig' : (0 : ℝ) ≤ d.sig := by exact_mod_cast hsig
    rcases hX with hX | ⟨h2, hf, hp2⟩
    · rw [hs]
      exact vf_ge_chord hp hpq' hX (h1.trans (by exact_mod_cast hBq)) hfl hfq
    · rw [vf_eq_zero h2.le]
      have : (d.sig : ℝ) * (X - d.p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsig' (by linarith)
      linarith

theorem okA_of_ok01 {B : B3} {d : ULeaf} (h : ok B d = true) (hm : d.mode = 0 ∨ d.mode = 1) :
    boxOK B d = true ∧ lowT B d = true ∧ okA B d = true ∧ okB B d = true := by
  unfold ok at h
  rcases hm with hm | hm <;> simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    simp_all

theorem pos_of_boxOK {B : B3} {d : ULeaf} (h : boxOK B d = true) :
    B.Pos ∧ 0 ≤ logLo B.l0 B.h0 d.nlog ∧ 0 ≤ logLo B.l1 B.h1 d.nlog ∧ kindOK B d = true := by
  unfold boxOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, a0⟩, a1⟩, hk⟩ := h
  exact ⟨⟨h1, h2, h3, h4.le, h5.le, h6.le⟩, a0, a1, hk⟩

/-- The numerator bound `𝔣(A) - 𝔣(B_{T₃}) ≤ chord - g(Bℓ)`, modes 0 and 1. -/
theorem num_le {B : B3} {d : ULeaf} (hA : okA B d = true) (hB : okB B d = true)
    (hT : lowT B d = true) (hl : (0 : ℝ) < B.l2) {t : Fin 3 → ℝ} (ht : B.Mem t) :
    vf ((ΘU - (t 0 + t 1 + t 2)) / t 2) - vf ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2) ≤
      (pa B d : ℝ) + (ma B d : ℝ) * ((ΘU - (t 0 + t 1 + t 2)) / t 2 - Amin B) -
        ((d.flp : ℝ) + (d.sig : ℝ) * ((d.ell.ev (emb t) - (t 0 + t 1 + t 2)) / t 2 - d.p)) := by
  have hz : 0 < t 2 := hl.trans_le ht.2.2.2.2.1
  obtain ⟨a0, a1⟩ := A_range ht hl
  obtain ⟨b0, b1⟩ := B_range d ht hl
  have e1 := fA_le hA a0 a1
  have e2 := fB_ge hB b0 b1
  have e3 : vf ((d.ell.ev (emb t) - (t 0 + t 1 + t 2)) / t 2) ≤
      vf ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2) :=
    vf_mono (div_le_div_of_nonneg_right (by linarith [lowT_sound hT ht]) hz.le)
  linarith

end ULeaf

end Goldbach1745928.V7.Upper.Num
