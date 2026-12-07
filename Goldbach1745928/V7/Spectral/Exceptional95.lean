import Goldbach1745928.V7.Spectral.Exceptional921
import Goldbach1745928.V7.Spectral.ExceptionalLS

/-!
# Lichtman Theorem 9.5 (DI Theorem 7) (owner: spec2)

`excS_95`: `S(Q,Y,N,1_{(N,N₁]}) ≪_ε (QN)^ε (1 + (NY/(Q+N)²)^θ)(Q+N)N`, from (9.19), (9.21) and
interpolation; `exceptional_average_interval_proved`: the statement of
`exceptional_average_interval` in `Proof.lean` (with `t_j` unfolded, and the large-sieve
statements as arguments); `exceptional_average_interval_of_LS`: from `SpectralLargeSieve D`.
-/

noncomputable section

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Spectral

lemma theta_le_self {x : ℝ} (hx : 1 ≤ x) : x ^ (7 / 32 : ℝ) ≤ x := by
  calc x ^ (7 / 32 : ℝ) ≤ x ^ (1 : ℝ) := rpow_mono_exp hx (by norm_num)
    _ = x := Real.rpow_one x

/-- `(a z)^θ ≤ a z^θ` for `a ≥ 1`, `z ≥ 0`. -/
lemma theta_mul_le {a z : ℝ} (ha : 1 ≤ a) (hz : 0 ≤ z) :
    (a * z) ^ (7 / 32 : ℝ) ≤ a * z ^ (7 / 32 : ℝ) := by
  rw [Real.mul_rpow (by linarith) hz]
  exact mul_le_mul_of_nonneg_right (theta_le_self ha) (by positivity)

lemma QN_pow_le {Q N a b : ℝ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hab : a ≤ b) :
    (Q * N) ^ a ≤ (Q * N) ^ b := rpow_mono_exp (by nlinarith) hab

set_option maxHeartbeats 2000000 in
/-- **Lichtman Theorem 9.5** for `excS`. -/
theorem excS_95 {D : SpectralFamily} (hK : KuznetsovHyp D) (hKS : KimSarnakHyp D)
    (hM : MaassLS D) (hH : HoloLS D) (hE : EisLS D) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ Q Y N : ℝ, 1 ≤ Q → 1 ≤ Y → 1 ≤ N →
      ∀ N1 : ℕ, ⌊N⌋₊ < N1 → N1 ≤ ⌊2 * N⌋₊ →
        excS D Q Y N (indC ⌊N⌋₊ N1) ≤
          C * (Q * N) ^ ε * (1 + (N * Y / (Q + N) ^ 2) ^ (7 / 32 : ℝ)) * (Q + N) * N := by
  intro ε hε
  set η := min ε 1 / 16
  have hη0 : 0 < η := by positivity
  have hη : η ≤ 1 / 16 := by
    have := min_le_right ε 1; simp only [η]; linarith
  have hηε : 6 * η ≤ ε := by
    have := min_le_left ε 1; simp only [η]; linarith
  obtain ⟨Cs, hCs, h921⟩ := excS_921 hK hKS hM hH hE η hη0 hη
  obtain ⟨C9, h919⟩ := excS_919 hK hKS hM hH hE (η / 3) (by positivity)
  set C9' := max C9 0
  have hC90 : 0 ≤ C9' := le_max_right _ _
  refine ⟨max (8 * C9') (4 * Cs), by positivity, ?_⟩
  intro Q Y N hQ hY hN N1 h1 h2
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < N := by linarith
  have hY0 : 0 < Y := by linarith
  have hQN1 : 1 ≤ Q * N := by nlinarith
  set z := N * Y / (Q + N) ^ 2
  have hz0 : 0 ≤ z := by positivity
  have hzt : 0 ≤ z ^ (7 / 32 : ℝ) := by positivity
  have hRHS0 : 0 ≤ (1 + z ^ (7 / 32 : ℝ)) * (Q + N) * N := by positivity
  have hQ2η : 1 ≤ Q ^ (2 * η) := Real.one_le_rpow hQ (by positivity)
  have hmax1 : 8 * C9' ≤ max (8 * C9') (4 * Cs) := le_max_left _ _
  have hmax2 : 4 * Cs ≤ max (8 * C9') (4 * Cs) := le_max_right _ _
  rcases le_or_gt (Q ^ (1 - 2 * η)) N with hb | hb
  · -- `N ≥ Q^{1-2η}`: interpolate to `Y₁ = Q + N` and use (9.19)
    have hY1 : 1 ≤ Q + N := by linarith
    have hint := excS_interp hKS hM hQ0.le hY hY1 (N := N) (by linarith) (indC ⌊N⌋₊ N1)
    have h9 := h919 Q N (Q + N) hQ hN hY1 N1 h1 h2
    have hQN : Q / N ≤ Q ^ (2 * η) := by
      rw [div_le_iff₀ hN0]
      have : Q = Q ^ (2 * η) * Q ^ (1 - 2 * η) := by
        rw [← Real.rpow_add hQ0]; ring_nf; exact (Real.rpow_one Q).symm
      calc Q = Q ^ (2 * η) * Q ^ (1 - 2 * η) := this
        _ ≤ Q ^ (2 * η) * N := mul_le_mul_of_nonneg_left hb (by positivity)
    have hratio : Y / (Q + N) = (Q + N) / N * z := by
      simp only [z]; field_simp
    have hQNN : (Q + N) / N ≤ 2 * Q ^ (2 * η) := by
      rw [add_div, div_self hN0.ne']; linarith
    have hfac : 1 + (Y / (Q + N)) ^ (7 / 32 : ℝ) ≤ 2 * Q ^ (2 * η) * (1 + z ^ (7 / 32 : ℝ)) := by
      rw [hratio]
      have h1' : ((Q + N) / N * z) ^ (7 / 32 : ℝ) ≤ (2 * Q ^ (2 * η) * z) ^ (7 / 32 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hQNN hz0) (by norm_num)
      have h2' := theta_mul_le (by linarith : 1 ≤ 2 * Q ^ (2 * η)) hz0
      nlinarith
    have hpow : (Q * N * (Q + N)) ^ (η / 3) ≤ 2 * (Q * N) ^ η := by
      have hle : Q * N * (Q + N) ≤ (2 * (Q * N)) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hs : Q + N ≤ 2 * (Q * N) := by nlinarith
        have h1' : Q * N * (Q + N) ≤ Q * N * (2 * (Q * N)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        have h2' : (Q * N) * (Q * N) ≤ (Q * N) * (Q * N) * (Q * N) :=
          le_mul_of_one_le_right (by positivity) hQN1
        nlinarith
      calc (Q * N * (Q + N)) ^ (η / 3) ≤ ((2 * (Q * N)) ^ (3 : ℝ)) ^ (η / 3) :=
            Real.rpow_le_rpow (by positivity) hle (by positivity)
        _ = (2 * (Q * N)) ^ η := by rw [← Real.rpow_mul (by positivity)]; ring_nf
        _ = 2 ^ η * (Q * N) ^ η := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (Q * N) ^ η := by
            gcongr
            calc (2 : ℝ) ^ η ≤ 2 ^ (1 : ℝ) := rpow_mono_exp (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
    have h9' : excS D Q (Q + N) N (indC ⌊N⌋₊ N1) ≤ C9' * (2 * (Q * N) ^ η) * (2 * (Q + N)) * N := by
      refine h9.trans ?_
      rcases le_or_gt 0 C9 with hC | hC
      · rw [show C9' = C9 from max_eq_left hC]
        gcongr; linarith
      · have : C9 * (Q * N * (Q + N)) ^ (η / 3) * (Q + N + (Q + N)) * N ≤ 0 := by
          have : 0 ≤ (Q * N * (Q + N)) ^ (η / 3) * (Q + N + (Q + N)) * N := by positivity
          nlinarith
        exact this.trans (by positivity)
    have hS0 := excS_nonneg D Q (Y := Q + N) (by linarith) N (indC ⌊N⌋₊ N1)
    have hQe : Q ^ (2 * η) * (Q * N) ^ η ≤ (Q * N) ^ ε := by
      have : Q ^ (2 * η) ≤ (Q * N) ^ (2 * η) :=
        Real.rpow_le_rpow hQ0.le (by nlinarith) (by positivity)
      calc Q ^ (2 * η) * (Q * N) ^ η ≤ (Q * N) ^ (2 * η) * (Q * N) ^ η := by gcongr
        _ = (Q * N) ^ (3 * η) := by rw [← Real.rpow_add (by positivity)]; ring_nf
        _ ≤ (Q * N) ^ ε := QN_pow_le hQ hN (by linarith)
    calc excS D Q Y N (indC ⌊N⌋₊ N1)
        ≤ (1 + (Y / (Q + N)) ^ (7 / 32 : ℝ)) * excS D Q (Q + N) N (indC ⌊N⌋₊ N1) := hint
      _ ≤ (2 * Q ^ (2 * η) * (1 + z ^ (7 / 32 : ℝ))) *
            (C9' * (2 * (Q * N) ^ η) * (2 * (Q + N)) * N) := mul_le_mul hfac h9' hS0 (by positivity)
      _ = 8 * C9' * (Q ^ (2 * η) * (Q * N) ^ η) * ((1 + z ^ (7 / 32 : ℝ)) * (Q + N) * N) := by ring
      _ ≤ max (8 * C9') (4 * Cs) * (Q * N) ^ ε * ((1 + z ^ (7 / 32 : ℝ)) * (Q + N) * N) := by
          gcongr
      _ = _ := by ring
  · -- `N < Q^{1-2η}`: interpolate to `Y₀ = Q^{2-2η}/N` and use (9.21)
    have hNQ : N ≤ Q := hb.le.trans (by
      calc Q ^ (1 - 2 * η) ≤ Q ^ (1 : ℝ) := rpow_mono_exp hQ (by linarith)
        _ = Q := Real.rpow_one Q)
    have hY01 := one_le_rpow_div hQ (by linarith : (1 : ℝ) ≤ 2 - 2 * η) hN0 hNQ
    set Y0 := Q ^ (2 - 2 * η) / N
    have hint := excS_interp hKS hM hQ0.le hY hY01 (N := N) (by linarith) (indC ⌊N⌋₊ N1)
    have h21 := h921 Q N hQ hN hNQ N1 h1 h2
    have hratio : Y / Y0 ≤ 4 * Q ^ (2 * η) * z := by
      simp only [Y0, z]
      have e : Q ^ (2 - 2 * η) = Q ^ (2 : ℝ) / Q ^ (2 * η) := by rw [← Real.rpow_sub hQ0]
      rw [e, Real.rpow_two]
      have hq : 0 < Q ^ (2 * η) := by positivity
      rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      have hQN2 : (Q + N) ^ 2 ≤ 4 * Q ^ 2 := by nlinarith
      field_simp
      have : 0 ≤ N * Y * Q ^ (2 * η) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hQN2 this]
    have hfac : 1 + (Y / Y0) ^ (7 / 32 : ℝ) ≤ 4 * Q ^ (2 * η) * (1 + z ^ (7 / 32 : ℝ)) := by
      have h1' : (Y / Y0) ^ (7 / 32 : ℝ) ≤ (4 * Q ^ (2 * η) * z) ^ (7 / 32 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hratio (by norm_num)
      have h2' := theta_mul_le (by linarith : 1 ≤ 4 * Q ^ (2 * η)) hz0
      nlinarith
    have hS0 := excS_nonneg D Q (Y := Y0) (by positivity) N (indC ⌊N⌋₊ N1)
    have hQ4 : Q ^ (1 + 4 * η) = Q ^ (4 * η) * Q := by
      rw [Real.rpow_add hQ0, Real.rpow_one]; ring
    have hQe : Q ^ (2 * η) * Q ^ (4 * η) ≤ (Q * N) ^ ε := by
      rw [← Real.rpow_add hQ0]
      calc Q ^ (2 * η + 4 * η) ≤ (Q * N) ^ (2 * η + 4 * η) :=
            Real.rpow_le_rpow hQ0.le (by nlinarith) (by positivity)
        _ ≤ (Q * N) ^ ε := QN_pow_le hQ hN (by linarith)
    calc excS D Q Y N (indC ⌊N⌋₊ N1)
        ≤ (1 + (Y / Y0) ^ (7 / 32 : ℝ)) * excS D Q Y0 N (indC ⌊N⌋₊ N1) := hint
      _ ≤ (4 * Q ^ (2 * η) * (1 + z ^ (7 / 32 : ℝ))) * (Cs * Q ^ (1 + 4 * η) * N) :=
          mul_le_mul hfac h21 hS0 (by positivity)
      _ = 4 * Cs * (Q ^ (2 * η) * Q ^ (4 * η)) * ((1 + z ^ (7 / 32 : ℝ)) * Q * N) := by
          rw [hQ4]; ring
      _ ≤ max (8 * C9') (4 * Cs) * (Q * N) ^ ε * ((1 + z ^ (7 / 32 : ℝ)) * (Q + N) * N) := by
          gcongr; linarith
      _ = _ := by ring

lemma rpow_four_eq {X : ℝ} (hX : 0 ≤ X) (t : ℝ) : X ^ (4 * t) = (X ^ 2) ^ (2 * t) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hX]; ring_nf

set_option maxHeartbeats 1000000 in
/-- **Lichtman Theorem 9.5** in the form of `exceptional_average_interval` (`Proof.lean`), with
`t_j = Im κ_j` unfolded and the large-sieve statements as arguments. -/
theorem exceptional_average_interval_proved {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) (hM : MaassLS D) (hH : HoloLS D) (hE : EisLS D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ Q X N : ℝ, 1 ≤ Q → 1 ≤ X → 1 ≤ N →
      ∀ N₁ : ℝ, N < N₁ → N₁ ≤ 2 * N → ∀ F : (q : ℕ) → Finset (D q).MaassIdx,
        ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ∑ j ∈ (F q).filter (fun j => (D q).IsExceptional j),
            X ^ (4 * ((D q).κ j).im) *
              ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N₁⌋₊, (D q).ρ j 1 n‖ ^ 2 ≤
          Cε * (Q * N) ^ ε * (1 + (N * X ^ 2 / (Q + N) ^ 2) ^ (7 / 32 : ℝ)) *
            (Q + N) * N := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := excS_95 hK hKS hM hH hE ε hε
  refine ⟨C, fun Q X N hQ hX hN N₁ hN1 hN12 F => ?_⟩
  have hRHS : 0 ≤ C * (Q * N) ^ ε * (1 + (N * X ^ 2 / (Q + N) ^ 2) ^ (7 / 32 : ℝ)) *
      (Q + N) * N := by
    have : 0 ≤ Q * N := by nlinarith
    have : 0 ≤ Q + N := by linarith
    positivity
  rcases le_or_gt ⌊N₁⌋₊ ⌊N⌋₊ with h | h
  · refine le_trans (le_of_eq ?_) hRHS
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.Ioc_eq_empty_of_le h]; simp
  have h2 : ⌊N₁⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_le_floor hN12
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  refine le_trans ?_ (hC Q (X ^ 2) N hQ hX2 hN ⌊N₁⌋₊ h h2)
  unfold excS
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨hq1, -⟩ := mem_levels (by linarith) hq
  refine le_trans (le_of_eq ?_) (sum_le_tsum_excTerm hKS hM hq1 hX2 N (by linarith)
    (indC ⌊N⌋₊ ⌊N₁⌋₊) (F q))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rpow_four_eq (by linarith) _]
  congr 2
  have := dyadic_ind_sum (by linarith : (0 : ℝ) ≤ N) h2 (fun k => (D q).ρ j 1 k) (fun _ => 1)
  simp only [one_mul] at this
  rw [← this]; rfl

/-- **Lichtman Theorem 9.5** from the published `SpectralLargeSieve D` (DI Theorem 2). -/
theorem exceptional_average_interval_of_LS {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) (hLS : SpectralLargeSieve D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ Q X N : ℝ, 1 ≤ Q → 1 ≤ X → 1 ≤ N →
      ∀ N₁ : ℝ, N < N₁ → N₁ ≤ 2 * N → ∀ F : (q : ℕ) → Finset (D q).MaassIdx,
        ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ∑ j ∈ (F q).filter (fun j => (D q).IsExceptional j),
            X ^ (4 * ((D q).κ j).im) *
              ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N₁⌋₊, (D q).ρ j 1 n‖ ^ 2 ≤
          Cε * (Q * N) ^ ε * (1 + (N * X ^ 2 / (Q + N) ^ 2) ^ (7 / 32 : ℝ)) *
            (Q + N) * N :=
  exceptional_average_interval_proved hK hKS (maassLS_of hLS) (holoLS_of hLS) (eisLS_of hLS)

end Goldbach1745928.V7.Spectral
