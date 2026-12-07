import Goldbach1745928.V7.Spectral.Thm102Exc95OneF

/-!
# (9.21) for `N ≥ 1/2`: the induction step (adapted from spec2)

spec2's `block_ind` and `case_c` (`Exceptional921b.lean`, `Exceptional921c.lean`) with
`1 ≤ N` weakened to `1/2 ≤ N` and the switched levels `e1S`.  spec2's `block_dir` is used as
is (its case `P' < N` forces `N > 1`).
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

set_option maxHeartbeats 1000000 in
theorem e1_block_ind {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D) {η : ℝ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 16) {Q N P' Cs : ℝ} (hQ : 1 ≤ Q) (hN : 1 / 2 ≤ N) (hP1 : 1 ≤ P') (hNP : N ≤ P')
    (hP'Q : P' ≤ Q) (hP'up : P' ≤ 15 * Q ^ (1 - 2 * η))
    (hQP : Q ≤ Real.exp 4 * Q ^ (2 * η) * P') (hCs : 0 ≤ Cs) (b : ℕ → ℂ)
    (hIH : excS D P' (P' ^ (2 - 2 * η) / N) N b ≤ Cs * P' ^ (1 + 4 * η) * N) :
    excS D P' (Q ^ (2 - 2 * η) / N) N b ≤ 450 * Real.exp 4 * Cs * Q ^ (1 + 3 * η) * N := by
  have hN0 : 0 < N := by linarith
  have hP0 : 0 < P' := by linarith
  have h22 : (1 : ℝ) ≤ 2 - 2 * η := by linarith
  have hY0 := one_le_rpow_div hQ h22 hN0 (hNP.trans hP'Q)
  have hY1 := one_le_rpow_div hP1 h22 hN0 hNP
  have hint := excS_interp hKS hM hP0.le hY0 hY1 (N := N) (by linarith) b
  refine hint.trans ?_
  set r := Q / P'
  have hr1 : 1 ≤ r := by rw [le_div_iff₀ hP0, one_mul]; exact hP'Q
  have hratio : Q ^ (2 - 2 * η) / N / (P' ^ (2 - 2 * η) / N) = r ^ (2 - 2 * η) := by
    rw [Real.div_rpow (by linarith) hP0.le]; field_simp
  rw [hratio, ← Real.rpow_mul (by linarith)]
  have hθ : (2 - 2 * η) * (7 / 32 : ℝ) ≤ 1 / 2 := by nlinarith
  have hr2 : r ≤ Real.exp 4 * Q ^ (2 * η) := by rw [div_le_iff₀ hP0]; exact hQP
  have hfac : 1 + r ^ ((2 - 2 * η) * (7 / 32 : ℝ)) ≤ 2 * Real.exp 4 * Q ^ η := by
    have h1 := theta_le_half hr1 hθ
    have h2 : r ^ (1 / 2 : ℝ) ≤ (Real.exp 4 * Q ^ (2 * η)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hr2 (by norm_num)
    rw [Real.mul_rpow (Real.exp_pos 4).le (by positivity), exp4_half,
      ← Real.rpow_mul (by linarith), show 2 * η * (1 / 2) = η by ring] at h2
    have he2 : Real.exp 2 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
    have he1 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have hQη : 1 ≤ Q ^ η := Real.one_le_rpow hQ hη0.le
    nlinarith
  have hP4 : P' ^ (1 + 4 * η) ≤ 225 * Q ^ (1 + 2 * η) := by
    have h1 : P' ^ (1 + 4 * η) ≤ (15 * Q ^ (1 - 2 * η)) ^ (1 + 4 * η) :=
      Real.rpow_le_rpow hP0.le hP'up (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by linarith)] at h1
    have h15 : (15 : ℝ) ^ (1 + 4 * η) ≤ 15 ^ (2 : ℝ) := rpow_mono_exp (by norm_num) (by linarith)
    have hQe : Q ^ ((1 - 2 * η) * (1 + 4 * η)) ≤ Q ^ (1 + 2 * η) :=
      rpow_mono_exp hQ (by nlinarith)
    norm_num at h15
    calc P' ^ (1 + 4 * η) ≤ 15 ^ (1 + 4 * η) * Q ^ ((1 - 2 * η) * (1 + 4 * η)) := h1
      _ ≤ 225 * Q ^ (1 + 2 * η) := mul_le_mul h15 hQe (by positivity) (by norm_num)
  have hS0 := excS_nonneg D P' (Y := P' ^ (2 - 2 * η) / N) (by positivity) N b
  have hQη : Q ^ (1 + 3 * η) = Q ^ η * Q ^ (1 + 2 * η) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  calc (1 + r ^ ((2 - 2 * η) * (7 / 32 : ℝ))) * excS D P' (P' ^ (2 - 2 * η) / N) N b
      ≤ (2 * Real.exp 4 * Q ^ η) * (Cs * (225 * Q ^ (1 + 2 * η)) * N) := by
        apply mul_le_mul hfac (hIH.trans _) hS0 (by positivity)
        gcongr
    _ = _ := by rw [hQη]; ring

set_option maxHeartbeats 2000000 in
theorem e1_case_c {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D) {η : ℝ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 16) {C92 Yt C9 Cs : ℝ}
    (h92 : ∀ Q N Y : ℝ, 1 ≤ Q → 1 / 2 ≤ N → Yt ≤ Y →
      ∀ N1 : ℕ, N1 ≤ ⌊2 * N⌋₊ → ∀ Bnd : ℝ,
        (∀ τ : ℝ, ∑ c ∈ e1S Q Y N N1, ∑' j, excTerm (D c) Y N (twc N N1 τ) j ≤
          (1 + τ ^ 2) * Bnd) →
        excS D Q Y N (indC ⌊N⌋₊ N1) ≤
          C92 * (1 + Real.log Y) * Bnd +
            C92 * (1 + Real.log Y) * (Q + N ^ (1 + 2 * η) + Y * N / Q) * N)
    (h919 : ∀ Q N Y : ℝ, 1 ≤ Q → 1 / 2 ≤ N → 1 ≤ Y → ∀ N1 : ℕ, ⌊N⌋₊ < N1 → N1 ≤ ⌊2 * N⌋₊ →
      excS D Q Y N (indC ⌊N⌋₊ N1) ≤ C9 * (Q * N * Y) ^ (η / 3) * (Q + N + Y) * N)
    (hCs : 0 ≤ Cs)
    (hCs2 : 2 * (24 * max C92 0 * (9 * Real.exp 4 * max C9 0) * (1 + 2 / (η / 2)) +
      3 * max C92 0 * (1 + 2 / η)) ≤ Cs)
    {Q N : ℝ} (hQ : 1 ≤ Q)
    (hQη : 2 * (24 * max C92 0 * (450 * Real.exp 4) * (1 + 2 / (η / 2))) ≤ Q ^ (η / 2))
    (hQY : Yt ≤ Q ^ (1 - 2 * η)) (hQe : Real.exp 4 ≤ Q ^ (1 - 2 * η))
    (hQ30 : 30 ≤ Q ^ (2 * η)) (hN : 1 / 2 ≤ N) (hNQ : N < Q ^ (1 - 2 * η)) {N1 : ℕ}
    (h1 : ⌊N⌋₊ < N1) (h2 : N1 ≤ ⌊2 * N⌋₊)
    (IH : ∀ (P' : ℝ) (n : ℕ), 1 ≤ P' → P' ≤ Q / 2 → N ≤ P' → ⌊N⌋₊ < n → n ≤ ⌊2 * N⌋₊ →
      excS D P' (P' ^ (2 - 2 * η) / N) N (indC ⌊N⌋₊ n) ≤ Cs * P' ^ (1 + 4 * η) * N) :
    excS D Q (Q ^ (2 - 2 * η) / N) N (indC ⌊N⌋₊ N1) ≤ Cs * Q ^ (1 + 4 * η) * N := by
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < N := by linarith
  set R := Q ^ (1 - 2 * η)
  have hR0 : 0 < R := by positivity
  have hRQ : Q ^ (2 * η) * R = Q := by
    simp only [R]; rw [← Real.rpow_add hQ0]; ring_nf; exact Real.rpow_one Q
  set Y0 := Q ^ (2 - 2 * η) / N
  have hY0N : Y0 * N / Q = R := by
    simp only [Y0, R]
    rw [div_mul_cancel₀ _ hN0.ne', ← Real.rpow_sub_one hQ0.ne']; ring_nf
  have hY0R : R ≤ Y0 := by
    rw [← hY0N, div_le_iff₀ hQ0]
    have : Y0 * N ≤ Y0 * Q := by
      have : N ≤ Q := hNQ.le.trans (by
        calc R ≤ Q ^ (1 : ℝ) := rpow_mono_exp hQ (by linarith)
          _ = Q := Real.rpow_one Q)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d4
  have he4 := exp4_gt
  have he5 := exp5_lt
  set P := Real.pi * R / Real.exp 4
  have hP0 : 0 < P := by positivity
  have hP1 : 1 ≤ P := by
    simp only [P]; rw [le_div_iff₀ (Real.exp_pos 4)]; nlinarith
  have hP15 : 256 * P ≤ 15 * R := by
    simp only [P]; rw [mul_div_assoc', div_le_iff₀ (Real.exp_pos 4)]; nlinarith
  have hRhalf : 15 * R ≤ Q / 2 := by rw [← hRQ]; nlinarith
  have hQP : ∀ P' : ℝ, P ≤ P' → Q ≤ Real.exp 4 * Q ^ (2 * η) * P' := by
    intro P' hP'
    have : Real.exp 4 * Q ^ (2 * η) * P = Real.pi * Q := by
      calc Real.exp 4 * Q ^ (2 * η) * P = Real.pi * (Q ^ (2 * η) * R) := by
            simp only [P]; field_simp
        _ = Real.pi * Q := by rw [hRQ]
    have hq : 0 ≤ Real.exp 4 * Q ^ (2 * η) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hP' hq]
  -- block bounds
  set Bb := (450 * Real.exp 4 * Cs + 9 * Real.exp 4 * max C9 0) * Q ^ (1 + 3 * η) * N
  have hC90 := le_max_right C9 0
  have hblock : ∀ P' : ℝ, P ≤ P' → P' ≤ 256 * P → ∀ n : ℕ, ⌊N⌋₊ < n → n ≤ N1 →
      excS D P' Y0 N (indC ⌊N⌋₊ n) ≤ Bb := by
    intro P' hP' hP'2 n hn1 hn2
    have hP'1 : 1 ≤ P' := hP1.trans hP'
    have hP'Q : P' ≤ Q := by linarith
    have hP'up : P' ≤ 15 * R := hP'2.trans hP15
    have hn2' := hn2.trans h2
    have hQ3 : 0 ≤ Q ^ (1 + 3 * η) * N := by positivity
    rcases le_or_gt N P' with hNP | hNP
    · have := e1_block_ind hKS hM hη0 hη hQ hN hP'1 hNP hP'Q hP'up (hQP P' hP') hCs _
        (IH P' n hP'1 (by linarith) hNP hn1 hn2')
      refine this.trans ?_
      simp only [Bb]
      nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos 4).le hC90) hQ3]
    · have := block_dir hKS hM hη0 hη
        (fun Q N Y hQ hN hY => h919 Q N Y hQ (by linarith) hY) hQ hP'1 hNP hNQ.le hP'Q (hQP P' hP') hn1 hn2'
      refine this.trans ?_
      simp only [Bb]
      nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos 4).le hCs) hQ3]
  have hS : ∀ c ∈ e1S Q Y0 N N1, P < c ∧ (c : ℝ) ≤ 4096 * P := by
    intro c hc
    obtain ⟨-, hlo, hhi⟩ := Finset.mem_filter.mp hc
    constructor
    · refine lt_of_le_of_lt ?_ hlo
      have hYN : Y0 * N = R * Q := by rw [← hY0N]; field_simp
      have e : 2 * Real.pi * Y0 * N = 2 * Real.pi * (R * Q) := by rw [← hYN]; ring
      simp only [P]
      rw [div_le_div_iff₀ (Real.exp_pos 4) (by positivity), e]
      have : 0 ≤ Real.pi * R * Q * Real.exp 4 := by positivity
      nlinarith
    · refine hhi.trans ?_
      have hK0 : (exc92K Y0 N1 : ℝ) ≤ 4 * Real.pi * Y0 * N1 := Nat.floor_le (by positivity)
      have hN1 : (N1 : ℝ) ≤ 2 * N :=
        (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
      rw [div_le_iff₀ hQ0]
      have h8 : Real.exp 1 * exc92K Y0 N1 ≤ 8 * Real.pi * Real.exp 1 * (Y0 * N) := by
        have := mul_le_mul_of_nonneg_left hK0 (Real.exp_pos 1).le
        have h4 := mul_le_mul_of_nonneg_left hN1
          (by positivity : 0 ≤ Real.exp 1 * (4 * Real.pi * Y0))
        nlinarith
      have hYN : Y0 * N = R * Q := by rw [← hY0N]; field_simp
      have he : Real.exp 5 = Real.exp 1 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
      have hPe : 4096 * P * Real.exp 4 = 4096 * Real.pi * R := by
        simp only [P]; field_simp
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [hYN] at h8
      have : 8 * Real.pi * Real.exp 1 * (R * Q) ≤ 4096 * P * Q := by
        have h1' : 8 * Real.exp 1 * Real.exp 4 ≤ 4096 := by nlinarith
        have : 8 * Real.pi * Real.exp 1 * (R * Q) * Real.exp 4 ≤ 4096 * P * Q * Real.exp 4 := by
          rw [show 4096 * P * Q * Real.exp 4 = 4096 * P * Real.exp 4 * Q by ring, hPe]
          have : 0 ≤ Real.pi * R * Q := by positivity
          nlinarith
        exact le_of_mul_le_mul_right this (Real.exp_pos 4)
      linarith
  have hBnd := e1_bnd_from_blocks hKS hM hP0.le (one_le_rpow_div hQ (by linarith) hN0
    (hNQ.le.trans (by calc R ≤ Q ^ (1 : ℝ) := rpow_mono_exp hQ (by linarith)
          _ = Q := Real.rpow_one Q))) hN h1 h2 _ hS
    (hblock P le_rfl (by linarith)) (hblock (16 * P) (by linarith) (by linarith))
    (hblock (256 * P) (by linarith) le_rfl)
  have hmain := h92 Q N Y0 hQ hN (hQY.trans hY0R) N1 h2 _ hBnd
  refine hmain.trans ?_
  -- final arithmetic
  set C92' := max C92 0
  have hC92 := le_max_left C92 0
  have hC920 := le_max_right C92 0
  have hBb0 : 0 ≤ Bb := by positivity
  have hY0Q2 : Y0 ≤ Q ^ (2 : ℝ) := by
    simp only [Y0]
    rw [div_le_iff₀ hN0]
    have e : Q ^ (2 : ℝ) = Q ^ (2 - 2 * η) * Q ^ (2 * η) := by
      rw [← Real.rpow_add hQ0]; ring_nf
    have h1 : 1 ≤ Q ^ (2 * η) * N := by nlinarith
    rw [e]
    calc Q ^ (2 - 2 * η) = Q ^ (2 - 2 * η) * 1 := (mul_one _).symm
      _ ≤ Q ^ (2 - 2 * η) * (Q ^ (2 * η) * N) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hY01 : 1 ≤ Y0 := (Real.one_le_rpow hQ (by linarith)).trans hY0R
  have hlog : 1 + Real.log Y0 ≤ (1 + 2 / η) * Q ^ η := by
    have := Real.log_le_log (by linarith) hY0Q2
    linarith [log_le_pow hQ hη0]
  have hNe : N ^ (1 + 2 * η) ≤ Q := by
    calc N ^ (1 + 2 * η) ≤ R ^ (1 + 2 * η) := Real.rpow_le_rpow hN0.le hNQ.le (by linarith)
      _ = Q ^ ((1 - 2 * η) * (1 + 2 * η)) := by simp only [R]; rw [← Real.rpow_mul hQ0.le]
      _ ≤ Q ^ (1 : ℝ) := rpow_mono_exp hQ (by nlinarith)
      _ = Q := Real.rpow_one Q
  have hRQ' : R ≤ Q := by
    calc R ≤ Q ^ (1 : ℝ) := rpow_mono_exp hQ (by linarith)
      _ = Q := Real.rpow_one Q
  have hsum3 : Q + N ^ (1 + 2 * η) + Y0 * N / Q ≤ 3 * Q := by rw [hY0N]; linarith
  have hlogpos : 0 ≤ 1 + Real.log Y0 := by linarith [Real.log_nonneg hY01]
  have hT2 : C92 * (1 + Real.log Y0) * (Q + N ^ (1 + 2 * η) + Y0 * N / Q) * N ≤
      3 * C92' * (1 + 2 / η) * Q ^ (1 + 3 * η) * N := by
    have hpos : 0 ≤ (1 + Real.log Y0) * (Q + N ^ (1 + 2 * η) + Y0 * N / Q) * N := by
      have : 0 ≤ Q + N ^ (1 + 2 * η) + Y0 * N / Q := by positivity
      positivity
    have h1' : C92 * (1 + Real.log Y0) * (Q + N ^ (1 + 2 * η) + Y0 * N / Q) * N ≤
        C92' * ((1 + 2 / η) * Q ^ η) * (3 * Q) * N := by
      calc C92 * (1 + Real.log Y0) * (Q + N ^ (1 + 2 * η) + Y0 * N / Q) * N
          = C92 * ((1 + Real.log Y0) * (Q + N ^ (1 + 2 * η) + Y0 * N / Q) * N) := by ring
        _ ≤ C92' * ((1 + Real.log Y0) * (Q + N ^ (1 + 2 * η) + Y0 * N / Q) * N) :=
          mul_le_mul_of_nonneg_right hC92 hpos
        _ ≤ C92' * ((1 + 2 / η) * Q ^ η * (3 * Q) * N) := by gcongr
        _ = _ := by ring
    have hQq : Q ^ η * Q ≤ Q ^ (1 + 3 * η) := by
      rw [show Q ^ η * Q = Q ^ (1 + η) by rw [Real.rpow_add hQ0, Real.rpow_one]; ring]
      exact rpow_mono_exp hQ (by linarith)
    refine h1'.trans ?_
    have : 0 ≤ C92' * (1 + 2 / η) := by positivity
    calc C92' * ((1 + 2 / η) * Q ^ η) * (3 * Q) * N = 3 * (C92' * (1 + 2 / η)) * (Q ^ η * Q) * N := by
          ring
      _ ≤ 3 * (C92' * (1 + 2 / η)) * Q ^ (1 + 3 * η) * N := by gcongr
      _ = _ := by ring
  have hLg : 1 + Real.log Y0 ≤ (1 + 2 / (η / 2)) * Q ^ (η / 2) := by
    have := Real.log_le_log (by linarith) hY0Q2
    linarith [log_le_pow hQ (by positivity : 0 < η / 2)]
  have hT1 : C92 * (1 + Real.log Y0) * (8 * (Bb + Bb + Bb)) ≤
      24 * C92' * (1 + Real.log Y0) * Bb := by
    have : 0 ≤ (1 + Real.log Y0) * Bb := mul_nonneg hlogpos hBb0
    nlinarith
  have hQ4 : Q ^ (1 + 4 * η) = Q ^ η * Q ^ (1 + 3 * η) := by
    rw [← Real.rpow_add hQ0]; ring_nf
  rw [hQ4]
  have hQ3 : 0 ≤ Q ^ (1 + 3 * η) * N := by positivity
  have hfin : 24 * C92' * (1 + Real.log Y0) * Bb +
      3 * C92' * (1 + 2 / η) * Q ^ (1 + 3 * η) * N ≤ Cs * (Q ^ η * Q ^ (1 + 3 * η)) * N := by
    simp only [Bb]
    set Lg := 1 + Real.log Y0
    set q2 := Q ^ (η / 2)
    have hq2 : q2 * q2 = Q ^ η := by simp only [q2]; rw [← Real.rpow_add hQ0]; ring_nf
    have hq21 : 1 ≤ q2 := Real.one_le_rpow hQ (by positivity)
    have hA : 24 * C92' * Lg * (450 * Real.exp 4) * Cs ≤ Cs * Q ^ η / 2 := by
      have hCx : 0 ≤ 24 * C92' * (450 * Real.exp 4) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hLg hCx
      have h2 := mul_le_mul_of_nonneg_right hQη (by linarith : 0 ≤ q2)
      have h3 : 24 * C92' * Lg * (450 * Real.exp 4) ≤ Q ^ η / 2 := by
        rw [← hq2]; linarith
      have := mul_le_mul_of_nonneg_right h3 hCs
      linarith
    have hB : 24 * C92' * Lg * (9 * Real.exp 4 * max C9 0) + 3 * C92' * (1 + 2 / η) ≤
        Cs * Q ^ η / 2 := by
      have hy : 0 ≤ 24 * C92' * (9 * Real.exp 4 * max C9 0) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hLg hy
      have hz : 0 ≤ 3 * C92' * (1 + 2 / η) := by positivity
      have h2 : 3 * C92' * (1 + 2 / η) ≤ 3 * C92' * (1 + 2 / η) * q2 :=
        le_mul_of_one_le_right hz hq21
      have hq2' : q2 ≤ Q ^ η := by rw [← hq2]; nlinarith
      have h3 := mul_le_mul_of_nonneg_right hCs2 (by linarith : 0 ≤ q2)
      have h4 := mul_le_mul_of_nonneg_left hq2' hCs
      linarith
    have e : 24 * C92' * Lg * ((450 * Real.exp 4 * Cs + 9 * Real.exp 4 * max C9 0) *
        Q ^ (1 + 3 * η) * N) + 3 * C92' * (1 + 2 / η) * Q ^ (1 + 3 * η) * N =
        (24 * C92' * Lg * (450 * Real.exp 4) * Cs + (24 * C92' * Lg * (9 * Real.exp 4 * max C9 0) +
          3 * C92' * (1 + 2 / η))) * (Q ^ (1 + 3 * η) * N) := by ring
    rw [e, show Cs * (Q ^ η * Q ^ (1 + 3 * η)) * N = (Cs * Q ^ η) * (Q ^ (1 + 3 * η) * N) by
      ring]
    exact mul_le_mul_of_nonneg_right (by linarith) hQ3
  linarith


end Goldbach1745928.V7.Spectral
