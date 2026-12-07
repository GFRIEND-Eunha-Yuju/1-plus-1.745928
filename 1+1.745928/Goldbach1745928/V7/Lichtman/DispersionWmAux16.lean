import Goldbach1745928.V7.Lichtman.DispersionWmAux15

/-!
# `LeafWmain` helpers XVI: the log-power inequalities `h1`–`h7` of `wm_combine`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

theorem wm_r1 {L lN ε τ A : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hlN : ε / 2 * L ≤ lN)
    (hτ : 0 ≤ τ) (hA : 0 ≤ A) :
    L ^ τ / lN ^ (τ + 2 * A) ≤ (2 / ε) ^ (τ + 2 * A) / L ^ (2 * A) := by
  have hL0 : 0 < L := by linarith
  have h0 : 0 < ε / 2 * L := by positivity
  have hA' : 0 ≤ τ + 2 * A := by linarith
  have k1 : (ε / 2 * L) ^ (τ + 2 * A) ≤ lN ^ (τ + 2 * A) :=
    Real.rpow_le_rpow h0.le hlN hA'
  have k2 : (ε / 2 * L) ^ (τ + 2 * A) = (ε / 2) ^ (τ + 2 * A) * (L ^ τ * L ^ (2 * A)) := by
    rw [Real.mul_rpow (by positivity) hL0.le, Real.rpow_add hL0]
  have k3 : (2 / ε) ^ (τ + 2 * A) * (ε / 2) ^ (τ + 2 * A) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    rw [show 2 / ε * (ε / 2) = 1 by field_simp, Real.one_rpow]
  have hp1 : 0 < (ε / 2) ^ (τ + 2 * A) := by positivity
  have hp2 : 0 < L ^ τ := by positivity
  have hp3 : 0 < L ^ (2 * A) := by positivity
  calc L ^ τ / lN ^ (τ + 2 * A) ≤ L ^ τ / (ε / 2 * L) ^ (τ + 2 * A) :=
        div_le_div_of_nonneg_left hp2.le (by positivity) k1
    _ = (2 / ε) ^ (τ + 2 * A) / L ^ (2 * A) := by
        rw [k2, div_eq_div_iff (by positivity) hp3.ne']
        have : (2 / ε) ^ (τ + 2 * A) * ((ε / 2) ^ (τ + 2 * A) * (L ^ τ * L ^ (2 * A))) =
            L ^ τ * L ^ (2 * A) * ((2 / ε) ^ (τ + 2 * A) * (ε / 2) ^ (τ + 2 * A)) := by ring
        rw [this, k3]; ring

theorem wm_r3 {L G A : ℝ} (hL : 1 ≤ L) (hG0 : 0 ≤ G) (hG : G ≤ 2 * L) :
    G ^ (2 ^ 6) / L ^ ((64 : ℝ) + 2 * A) ≤ 2 ^ 64 / L ^ (2 * A) := by
  have hL0 : 0 < L := by linarith
  have k1 : G ^ (2 ^ 6) ≤ (2 * L) ^ 64 := by
    norm_num; rw [mul_pow] at *; exact (pow_le_pow_left₀ hG0 hG 64).trans_eq (mul_pow _ _ _)
  have k2 : L ^ ((64 : ℝ) + 2 * A) = L ^ 64 * L ^ (2 * A) := by
    rw [Real.rpow_add hL0]; norm_cast
  rw [k2]
  have hp : 0 < L ^ (2 * A) := by positivity
  rw [div_le_div_iff₀ (by positivity) hp]
  have : (0 : ℝ) < L ^ 64 := by positivity
  calc G ^ (2 ^ 6) * L ^ (2 * A) ≤ 2 ^ 64 * L ^ 64 * L ^ (2 * A) :=
        mul_le_mul_of_nonneg_right (k1.trans_eq (mul_pow _ _ _)) hp.le
    _ = _ := by ring

theorem wm_r2 {L lN K₁ τ A Cb P N V : ℝ} (hL : 1 ≤ L) (hlN1 : 1 ≤ lN) (hlN : lN ≤ 2 * L)
    (hK : 0 ≤ K₁) (hCb : 0 ≤ Cb) (hP : 0 < P) (hV : V ≤ N / P)
    (hX : 648 * Cb * 2 ^ K₁ * L ^ (τ + K₁ + 2 * A) ≤ V) :
    648 * Cb * L ^ τ * lN ^ K₁ * P * L ^ (2 * A) ≤ N := by
  have hL0 : 0 < L := by linarith
  have k1 : lN ^ K₁ ≤ 2 ^ K₁ * L ^ K₁ := by
    rw [← Real.mul_rpow (by norm_num) hL0.le]
    exact Real.rpow_le_rpow (by linarith) hlN hK
  have k2 : L ^ (τ + K₁ + 2 * A) = L ^ τ * L ^ K₁ * L ^ (2 * A) := by
    rw [Real.rpow_add hL0, Real.rpow_add hL0]
  have hVN : V * P ≤ N := by rwa [le_div_iff₀ hP] at hV
  have : 648 * Cb * L ^ τ * lN ^ K₁ * P * L ^ (2 * A) ≤
      648 * Cb * L ^ τ * (2 ^ K₁ * L ^ K₁) * P * L ^ (2 * A) := by gcongr
  refine this.trans ?_
  have : 648 * Cb * L ^ τ * (2 ^ K₁ * L ^ K₁) * P * L ^ (2 * A) =
      (648 * Cb * 2 ^ K₁ * L ^ (τ + K₁ + 2 * A)) * P := by rw [k2]; ring
  rw [this]
  nlinarith

theorem wm_r4 {L A P N V : ℝ} (hL : 1 ≤ L) (hP : 0 < P) (hV : V ≤ N / P)
    (hX : 50 * L ^ (2 * A + 1) ≤ V) :
    2 * (1 + 2 * (12 * L)) * L ^ (2 * A) * P ≤ N := by
  have hL0 : 0 < L := by linarith
  have k : L ^ (2 * A + 1) = L ^ (2 * A) * L := by rw [Real.rpow_add_one hL0.ne']
  have hVN : V * P ≤ N := by rwa [le_div_iff₀ hP] at hV
  have hp : 0 < L ^ (2 * A) := by positivity
  have : 2 * (1 + 2 * (12 * L)) * L ^ (2 * A) ≤ 50 * L ^ (2 * A + 1) := by
    rw [k]; nlinarith
  nlinarith

theorem wm_r6 {L A z : ℝ} (hL : 1 ≤ L) (hX : 192 * L ^ (2 * A + 1) ≤ z) :
    16 * (12 * L) * L ^ (2 * A) ≤ z := by
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_add_one hL0.ne'] at hX
  linarith

theorem wm_r7 {L A z : ℝ} (hL : 1 ≤ L) (hX : 544 * 12 * 9 ^ 5 * L ^ (2 * A + 11) ≤ z) :
    544 * (12 * L) * (9 * L ^ 2) ^ 5 * L ^ (2 * A) ≤ z := by
  have hL0 : 0 < L := by linarith
  have k : L ^ (2 * A + 11) = L ^ (2 * A) * L ^ 11 := by
    rw [Real.rpow_add hL0]; norm_cast
  rw [k] at hX
  have : 544 * (12 * L) * (9 * L ^ 2) ^ 5 * L ^ (2 * A) =
      544 * 12 * 9 ^ 5 * (L ^ (2 * A) * L ^ 11) := by ring
  linarith

end

end Goldbach1745928.V7.Lichtman
