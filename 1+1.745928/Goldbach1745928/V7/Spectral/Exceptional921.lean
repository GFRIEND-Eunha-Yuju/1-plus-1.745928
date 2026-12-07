import Goldbach1745928.V7.Spectral.Exceptional921c

/-!
# Lichtman (9.21) (owner: spec2)

`S(Q, Q^{2-2η}/N, N, 1_{(N,N₁]}) ≤ C Q^{1+4η} N` for `1 ≤ N ≤ Q`, by induction on `⌊Q⌋`.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

lemma pow_ge_of_root {A Q p : ℝ} (hA : 0 ≤ A) (hp : 0 < p) (h : A ^ (1 / p) ≤ Q) :
    A ≤ Q ^ p := by
  have := Real.rpow_le_rpow (by positivity) h hp.le
  rwa [← Real.rpow_mul hA, one_div_mul_cancel hp.ne', Real.rpow_one] at this

lemma sq_le_pow {A Q η : ℝ} (hA : 0 ≤ A) (hQ : 1 ≤ Q) (hη : η ≤ 1 / 16)
    (h : A ^ (2 : ℝ) ≤ Q) : A ≤ Q ^ (1 - 2 * η) := by
  have h1 : (A ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ Q ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  rw [← Real.rpow_mul hA, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h1
  exact h1.trans (rpow_mono_exp hQ (by linarith))

lemma cube_rpow_le {a b c Q η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (haQ : a ≤ Q)
    (hbQ : b ≤ Q) (hcQ : c ≤ Q) (hη : 0 ≤ η) : (a * b * c) ^ (η / 3) ≤ Q ^ η := by
  have hQ : 0 ≤ Q := ha.trans haQ
  calc (a * b * c) ^ (η / 3) ≤ (Q * Q * Q) ^ (η / 3) :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul (mul_le_mul haQ hbQ hb hQ) hcQ hc (by positivity)) (by positivity)
    _ = Q ^ η := by
        have e : Q * Q * Q = Q ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        rw [e, ← Real.rpow_mul hQ]; ring_nf

set_option maxHeartbeats 2000000 in
/-- **Lichtman (9.21)**. -/
theorem excS_921 {D : SpectralFamily} (hK : KuznetsovHyp D) (hKS : KimSarnakHyp D)
    (hM : MaassLS D) (hH : HoloLS D) (hE : EisLS D) :
    ∀ η : ℝ, 0 < η → η ≤ 1 / 16 → ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ Q N : ℝ, 1 ≤ Q → 1 ≤ N → N ≤ Q →
      ∀ N1 : ℕ, ⌊N⌋₊ < N1 → N1 ≤ ⌊2 * N⌋₊ →
        excS D Q (Q ^ (2 - 2 * η) / N) N (indC ⌊N⌋₊ N1) ≤ Cs * Q ^ (1 + 4 * η) * N := by
  intro η hη0 hη
  obtain ⟨C92, Yt, hYt, h92⟩ := excS_lemma92 hK hKS hM hH hE (2 * η) (by positivity)
  obtain ⟨C9, h919⟩ := excS_919 hK hKS hM hH hE (η / 3) (by positivity)
  obtain ⟨CL, hCL⟩ := excS_LS hKS hM 1 one_pos
  set A1 := 2 * (24 * max C92 0 * (450 * Real.exp 4) * (1 + 2 / (η / 2)))
  have hA1 : 0 ≤ A1 := by positivity
  set Q0 := max (max (A1 ^ (1 / (η / 2))) (Yt ^ (2 : ℝ)))
    (max (Real.exp 4 ^ (2 : ℝ)) ((30 : ℝ) ^ (1 / (2 * η))))
  have hQ0Y : Yt ^ (2 : ℝ) ≤ Q0 := (le_max_right _ _).trans (le_max_left _ _)
  have hQ04 : (4 : ℝ) ≤ Q0 := by
    refine le_trans ?_ hQ0Y
    have := Real.rpow_le_rpow (by norm_num) hYt (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at this ⊢; linarith
  set Ca := 2 * max CL 0 * Q0 ^ (2 : ℝ) * (Q0 + Q0 ^ (2 : ℝ))
  set Cb := 3 * max C9 0
  set Cc := 2 * (24 * max C92 0 * (9 * Real.exp 4 * max C9 0) * (1 + 2 / (η / 2)) +
    3 * max C92 0 * (1 + 2 / η))
  set Cs := max (max Ca Cb) Cc
  have hCL0 := le_max_right CL 0
  have hC90 := le_max_right C9 0
  have hCa : 0 ≤ Ca := by positivity
  have hCs : 0 ≤ Cs := hCa.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Cs, hCs, ?_⟩
  have key : ∀ m : ℕ, ∀ Q N : ℝ, 1 ≤ Q → Q < m → 1 ≤ N → N ≤ Q →
      ∀ N1 : ℕ, ⌊N⌋₊ < N1 → N1 ≤ ⌊2 * N⌋₊ →
        excS D Q (Q ^ (2 - 2 * η) / N) N (indC ⌊N⌋₊ N1) ≤ Cs * Q ^ (1 + 4 * η) * N := by
    intro m
    induction m with
    | zero => intro Q N hQ hm; exfalso; push_cast at hm; linarith
    | succ m ih =>
      intro Q N hQ hm hN hNQ N1 h1 h2
      have hQ0 : 0 < Q := by linarith
      have hN0 : 0 < N := by linarith
      have h22 : (1 : ℝ) ≤ 2 - 2 * η := by linarith
      have hY01 := one_le_rpow_div hQ h22 hN0 hNQ
      have hQ41 : 1 ≤ Q ^ (1 + 4 * η) := Real.one_le_rpow hQ (by linarith)
      have hQ4 : Q ≤ Q ^ (1 + 4 * η) := by
        calc Q = Q ^ (1 : ℝ) := (Real.rpow_one Q).symm
          _ ≤ _ := rpow_mono_exp hQ (by linarith)
      by_cases ha : Q ≤ Q0
      · -- small `Q`: spectral large sieve (9.10)
        have hL := hCL Q N (Q ^ (2 - 2 * η) / N) hQ (by linarith) hY01 (indC ⌊N⌋₊ N1)
        have hl2 : l2sq N (indC ⌊N⌋₊ N1) ≤ 2 * N := l2_indC hN h2
        have hl20 : 0 ≤ l2sq N (indC ⌊N⌋₊ N1) := by unfold l2sq; positivity
        set Y := Q ^ (2 - 2 * η) / N
        have hY2 : Y ^ (7 / 32 : ℝ) ≤ Q0 ^ (2 : ℝ) := by
          calc Y ^ (7 / 32 : ℝ) ≤ Y ^ (1 : ℝ) := rpow_mono_exp hY01 (by norm_num)
            _ = Y := Real.rpow_one Y
            _ ≤ Q ^ (2 - 2 * η) := div_le_self (by positivity) hN
            _ ≤ Q ^ (2 : ℝ) := rpow_mono_exp hQ (by linarith)
            _ ≤ Q0 ^ (2 : ℝ) := Real.rpow_le_rpow hQ0.le ha (by norm_num)
        have hNn : Q + N ^ (1 + 1 : ℝ) ≤ Q0 + Q0 ^ (2 : ℝ) := by
          have : N ^ (1 + 1 : ℝ) ≤ Q0 ^ (2 : ℝ) := by
            rw [show (1 + 1 : ℝ) = 2 by norm_num]
            exact Real.rpow_le_rpow hN0.le (hNQ.trans ha) (by norm_num)
          linarith
        have hYp : 0 ≤ Y ^ (7 / 32 : ℝ) := by positivity
        have hNp : 0 ≤ Q + N ^ (1 + 1 : ℝ) := by positivity
        calc excS D Q Y N (indC ⌊N⌋₊ N1)
            ≤ CL * Y ^ (7 / 32 : ℝ) * (Q + N ^ (1 + 1 : ℝ)) * l2sq N (indC ⌊N⌋₊ N1) := hL
          _ ≤ max CL 0 * Y ^ (7 / 32 : ℝ) * (Q + N ^ (1 + 1 : ℝ)) *
                l2sq N (indC ⌊N⌋₊ N1) := by
              have := le_max_left CL 0
              have : 0 ≤ Y ^ (7 / 32 : ℝ) * (Q + N ^ (1 + 1 : ℝ)) * l2sq N (indC ⌊N⌋₊ N1) := by
                positivity
              nlinarith
          _ ≤ max CL 0 * Q0 ^ (2 : ℝ) * (Q0 + Q0 ^ (2 : ℝ)) * (2 * N) := by gcongr
          _ = Ca * N := by simp only [Ca]; ring
          _ ≤ Cs * Q ^ (1 + 4 * η) * N := by
              have : Ca ≤ Cs := (le_max_left _ _).trans (le_max_left _ _)
              have : Ca ≤ Cs * Q ^ (1 + 4 * η) := by nlinarith
              exact mul_le_mul_of_nonneg_right this hN0.le
      by_cases hb : Q ^ (1 - 2 * η) ≤ N
      · -- `N ≥ Q^{1-2η}`: (9.19) directly
        set Y := Q ^ (2 - 2 * η) / N
        have hYQ : Y ≤ Q := by
          simp only [Y]
          rw [div_le_iff₀ hN0]
          have : Q ^ (2 - 2 * η) = Q * Q ^ (1 - 2 * η) := by
            rw [← Real.rpow_one_add' hQ0.le (by linarith)]; ring_nf
          rw [this]; exact mul_le_mul_of_nonneg_left hb hQ0.le
        have h9 := h919 Q N Y hQ hN hY01 N1 h1 h2
        have hp := cube_rpow_le hQ0.le hN0.le (by positivity) le_rfl hNQ hYQ hη0.le
        have hs : Q + N + Y ≤ 3 * Q := by linarith
        have h9' : excS D Q Y N (indC ⌊N⌋₊ N1) ≤ max C9 0 * Q ^ η * (3 * Q) * N := by
          refine h9.trans ?_
          rcases le_or_gt 0 C9 with hC | hC
          · rw [max_eq_left hC]; gcongr
          · have : C9 * (Q * N * Y) ^ (η / 3) * (Q + N + Y) * N ≤ 0 := by
              have : 0 ≤ (Q * N * Y) ^ (η / 3) * (Q + N + Y) * N := by positivity
              nlinarith
            exact this.trans (by positivity)
        refine h9'.trans ?_
        have hQe : Q ^ η * Q ≤ Q ^ (1 + 4 * η) := by
          rw [show Q ^ η * Q = Q ^ (1 + η) by rw [Real.rpow_add hQ0, Real.rpow_one]; ring]
          exact rpow_mono_exp hQ (by linarith)
        have hCb : Cb ≤ Cs := (le_max_right _ _).trans (le_max_left _ _)
        calc max C9 0 * Q ^ η * (3 * Q) * N = Cb * (Q ^ η * Q) * N := by simp only [Cb]; ring
          _ ≤ Cs * Q ^ (1 + 4 * η) * N := by gcongr
      · -- induction step
        push Not at ha hb
        have hQη : A1 ≤ Q ^ (η / 2) := pow_ge_of_root hA1 (by positivity)
          (((le_max_left _ _).trans (le_max_left _ _)).trans ha.le)
        have hQY : Yt ≤ Q ^ (1 - 2 * η) := sq_le_pow (by linarith) hQ hη (hQ0Y.trans ha.le)
        have hQe : Real.exp 4 ≤ Q ^ (1 - 2 * η) := sq_le_pow (Real.exp_pos 4).le hQ hη
          (((le_max_left _ _).trans (le_max_right _ _)).trans ha.le)
        have hQ30 : (30 : ℝ) ≤ Q ^ (2 * η) := pow_ge_of_root (by norm_num) (by positivity)
          (((le_max_right _ _).trans (le_max_right _ _)).trans ha.le)
        have hCc : Cc ≤ Cs := le_max_right _ _
        refine case_c hKS hM hη0 hη h92 h919 hCs hCc hQ hQη hQY hQe hQ30 hN hb h1 h2 ?_
        intro P' n hP'1 hP'Q hNP hn1 hn2
        refine ih P' N hP'1 ?_ hN hNP n hn1 hn2
        have : (Q : ℝ) < (m : ℝ) + 1 := by exact_mod_cast hm
        linarith
  intro Q N hQ hN hNQ N1 h1 h2
  exact key (⌊Q⌋₊ + 1) Q N hQ (by exact_mod_cast Nat.lt_floor_add_one Q) hN hNQ N1 h1 h2

end Goldbach1745928.V7.Spectral
