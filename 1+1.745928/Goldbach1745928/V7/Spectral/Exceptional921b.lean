import Goldbach1745928.V7.Spectral.Exceptional921a

/-!
# (9.21): bounds for one block of switched levels (owner: spec2)

`block_ind`: from the induction hypothesis at level `P' ≤ 15Q^{1-2η}`, `N ≤ P'`.
`block_dir`: directly from (9.19) when `P' < N`.
Both give `S(P', Q^{2-2η}/N, N) ≪ Q^{1+3η} N`.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

lemma rpow_mono_exp {Q a b : ℝ} (hQ : 1 ≤ Q) (hab : a ≤ b) : Q ^ a ≤ Q ^ b :=
  Real.rpow_le_rpow_of_exponent_le hQ hab

lemma one_le_rpow_div {Q N : ℝ} {a : ℝ} (hQ : 1 ≤ Q) (ha : 1 ≤ a) (hN : 0 < N) (hNQ : N ≤ Q) :
    1 ≤ Q ^ a / N := by
  rw [le_div_iff₀ hN, one_mul]
  calc N ≤ Q := hNQ
    _ = Q ^ (1 : ℝ) := (Real.rpow_one Q).symm
    _ ≤ Q ^ a := rpow_mono_exp hQ ha

lemma exp4_half : Real.exp 4 ^ (1 / 2 : ℝ) = Real.exp 2 := by
  rw [← Real.exp_mul]; norm_num

/-- Interpolation factor with a power saving: `x^θ ≤ x^{1/2}` for `x ≥ 1`. -/
lemma theta_le_half {x : ℝ} (hx : 1 ≤ x) {e : ℝ} (he : e ≤ 1 / 2) :
    x ^ e ≤ x ^ (1 / 2 : ℝ) := rpow_mono_exp hx he

set_option maxHeartbeats 1000000 in
theorem block_ind {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D) {η : ℝ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 16) {Q N P' Cs : ℝ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hNP : N ≤ P')
    (hP'Q : P' ≤ Q) (hP'up : P' ≤ 15 * Q ^ (1 - 2 * η))
    (hQP : Q ≤ Real.exp 4 * Q ^ (2 * η) * P') (hCs : 0 ≤ Cs) (b : ℕ → ℂ)
    (hIH : excS D P' (P' ^ (2 - 2 * η) / N) N b ≤ Cs * P' ^ (1 + 4 * η) * N) :
    excS D P' (Q ^ (2 - 2 * η) / N) N b ≤ 450 * Real.exp 4 * Cs * Q ^ (1 + 3 * η) * N := by
  have hN0 : 0 < N := by linarith
  have hP1 : 1 ≤ P' := hN.trans hNP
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

lemma theta_le_one_add_half {x : ℝ} (hx : 0 ≤ x) : x ^ (7 / 32 : ℝ) ≤ 1 + x ^ (1 / 2 : ℝ) := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 7 / 32)
    have : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
    linarith
  · have := rpow_mono_exp h.le (by norm_num : (7 / 32 : ℝ) ≤ 1 / 2)
    linarith

set_option maxHeartbeats 1000000 in
theorem block_dir {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D) {η : ℝ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 16) {C9 : ℝ}
    (h919 : ∀ Q N Y : ℝ, 1 ≤ Q → 1 ≤ N → 1 ≤ Y → ∀ N1 : ℕ, ⌊N⌋₊ < N1 → N1 ≤ ⌊2 * N⌋₊ →
      excS D Q Y N (indC ⌊N⌋₊ N1) ≤ C9 * (Q * N * Y) ^ (η / 3) * (Q + N + Y) * N)
    {Q N P' : ℝ} (hQ : 1 ≤ Q) (hP1 : 1 ≤ P') (hPN : P' < N) (hNQ : N ≤ Q ^ (1 - 2 * η))
    (hP'Q : P' ≤ Q) (hQP : Q ≤ Real.exp 4 * Q ^ (2 * η) * P') {n : ℕ} (h1 : ⌊N⌋₊ < n)
    (h2 : n ≤ ⌊2 * N⌋₊) :
    excS D P' (Q ^ (2 - 2 * η) / N) N (indC ⌊N⌋₊ n) ≤
      9 * Real.exp 4 * max C9 0 * Q ^ (1 + 3 * η) * N := by
  have hN : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hP0 : 0 < P' := by linarith
  have hQ0 : 0 < Q := by linarith
  have hNQ' : N ≤ Q := hNQ.trans (by
    calc Q ^ (1 - 2 * η) ≤ Q ^ (1 : ℝ) := rpow_mono_exp hQ (by linarith)
      _ = Q := Real.rpow_one Q)
  have h22 : (1 : ℝ) ≤ 2 - 2 * η := by linarith
  have hY0 := one_le_rpow_div hQ h22 hN0 hNQ'
  have hint := excS_interp hKS hM hP0.le hY0 hN (N := N) (by linarith) (indC ⌊N⌋₊ n)
  have h9 := h919 P' N N hP1 hN hN n h1 h2
  have hS0 := excS_nonneg D P' (Y := N) (by linarith) N (indC ⌊N⌋₊ n)
  have hC9 := le_max_left C9 0
  have hC90 := le_max_right C9 0
  -- interpolation factor
  set x := Q ^ (2 - 2 * η) / N / N
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ Real.exp 8 * Q ^ (2 * η) := by
    have hQ2 : Q ^ (2 - 2 * η) = Q ^ (2 : ℝ) / Q ^ (2 * η) := by
      rw [← Real.rpow_sub hQ0]
    have hsq : Q ^ (2 : ℝ) ≤ Real.exp 8 * Q ^ (4 * η) * P' ^ 2 := by
      have := mul_le_mul hQP hQP hQ0.le (by positivity)
      have e8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
      have e4 : Q ^ (4 * η) = Q ^ (2 * η) * Q ^ (2 * η) := by
        rw [← Real.rpow_add hQ0]; ring_nf
      rw [Real.rpow_two, e8, e4]; nlinarith
    have hQη : 0 < Q ^ (2 * η) := by positivity
    simp only [x]
    rw [hQ2, div_div, div_div, div_le_iff₀ (by positivity)]
    have hNP2 : P' ^ 2 ≤ N * N := by nlinarith
    have e4 : Q ^ (4 * η) = Q ^ (2 * η) * Q ^ (2 * η) := by
      rw [← Real.rpow_add hQ0]; ring_nf
    rw [e4] at hsq
    have : Real.exp 8 * Q ^ (2 * η) * Q ^ (2 * η) * P' ^ 2 ≤
        Real.exp 8 * Q ^ (2 * η) * Q ^ (2 * η) * (N * N) := by gcongr
    nlinarith
  have hfac : 1 + x ^ (7 / 32 : ℝ) ≤ 3 * Real.exp 4 * Q ^ η := by
    have h1 := theta_le_one_add_half hx0
    have h2 : x ^ (1 / 2 : ℝ) ≤ (Real.exp 8 * Q ^ (2 * η)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hx0 hx (by norm_num)
    have e8 : Real.exp 8 ^ (1 / 2 : ℝ) = Real.exp 4 := by rw [← Real.exp_mul]; norm_num
    rw [Real.mul_rpow (Real.exp_pos 8).le (by positivity), e8,
      ← Real.rpow_mul hQ0.le, show 2 * η * (1 / 2) = η by ring] at h2
    have he1 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have hQη : 1 ≤ Q ^ η := Real.one_le_rpow hQ hη0.le
    nlinarith
  -- the (9.19) bound
  have hpow : (P' * N * N) ^ (η / 3) ≤ Q ^ η := by
    calc (P' * N * N) ^ (η / 3) ≤ (Q * Q * Q) ^ (η / 3) :=
          Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
      _ = Q ^ η := by
          have e : Q * Q * Q = Q ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          rw [e, ← Real.rpow_mul hQ0.le]; ring_nf
  have hsum3 : P' + N + N ≤ 3 * Q ^ (1 - 2 * η) := by linarith
  have h9' : excS D P' N N (indC ⌊N⌋₊ n) ≤ max C9 0 * Q ^ η * (3 * Q ^ (1 - 2 * η)) * N := by
    refine h9.trans ?_
    have : C9 * (P' * N * N) ^ (η / 3) ≤ max C9 0 * Q ^ η :=
      (mul_le_mul_of_nonneg_right hC9 (by positivity)).trans
        (mul_le_mul_of_nonneg_left hpow hC90)
    have h0 : 0 ≤ C9 * (P' * N * N) ^ (η / 3) ∨ C9 * (P' * N * N) ^ (η / 3) < 0 :=
      le_or_gt _ _
    rcases h0 with h0 | h0
    · exact mul_le_mul_of_nonneg_right (mul_le_mul this hsum3 (by positivity)
        (by positivity)) hN0.le
    · have : C9 * (P' * N * N) ^ (η / 3) * (P' + N + N) * N ≤ 0 := by
        have : 0 ≤ (P' + N + N) * N := by positivity
        nlinarith
      exact this.trans (by positivity)
  have hratio : Q ^ (2 - 2 * η) / N / N = x := rfl
  refine hint.trans ?_
  have hQe : Q ^ η * Q ^ η * Q ^ (1 - 2 * η) = Q ^ (1 : ℝ) := by
    rw [← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; ring_nf
  have hQ1 : Q ^ (1 : ℝ) ≤ Q ^ (1 + 3 * η) := rpow_mono_exp hQ (by linarith)
  calc (1 + x ^ (7 / 32 : ℝ)) * excS D P' N N (indC ⌊N⌋₊ n)
      ≤ (3 * Real.exp 4 * Q ^ η) * (max C9 0 * Q ^ η * (3 * Q ^ (1 - 2 * η)) * N) :=
        mul_le_mul hfac h9' hS0 (by positivity)
    _ = 9 * Real.exp 4 * max C9 0 * (Q ^ η * Q ^ η * Q ^ (1 - 2 * η)) * N := by ring
    _ ≤ _ := by rw [hQe]; gcongr

end Goldbach1745928.V7.Spectral
