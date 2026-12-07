import Goldbach1745928.V7.Lichtman.DispersionWmAux12

/-!
# `LeafWmain` helpers XIII: final real algebra

Each piece of the bound is `≤ kᵢ · U`, `U = κ N²/(P L₂)` (`L₂ = (log x)^{2A}`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

theorem wm_alg_a {κ N P T lN A' Cb D₁ L₂ : ℝ} (hκ : 0 ≤ κ) (hP : 0 < P) (hCb : 0 ≤ Cb)
    (hlN : 0 < lN ^ A') (hL₂ : 0 < L₂) (h1 : T / lN ^ A' ≤ D₁ / L₂) :
    81 * κ / P * (T * (Cb * N ^ 2 / lN ^ A')) ≤ 81 * Cb * D₁ * (κ * N ^ 2 / (P * L₂)) := by
  have e1 : 81 * κ / P * (T * (Cb * N ^ 2 / lN ^ A')) =
      81 * Cb * (κ * N ^ 2 / P) * (T / lN ^ A') := by field_simp
  have e2 : 81 * Cb * D₁ * (κ * N ^ 2 / (P * L₂)) = 81 * Cb * (κ * N ^ 2 / P) * (D₁ / L₂) := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem wm_alg_b {κ N P T lN K₀ Cb L₂ : ℝ} (hκ : 0 ≤ κ) (hN : 0 ≤ N) (hP : 0 < P)
    (hL₂ : 0 < L₂) (h2 : 648 * Cb * T * lN ^ K₀ * P * L₂ ≤ N) :
    81 * κ / P * (T * (Cb * (8 * P) * N * lN ^ K₀)) ≤ κ * N ^ 2 / (P * L₂) := by
  have e1 : 81 * κ / P * (T * (Cb * (8 * P) * N * lN ^ K₀)) =
      κ * N * (648 * Cb * T * lN ^ K₀ * P * L₂) / (P * L₂) := by field_simp; ring
  rw [e1, show κ * N ^ 2 = κ * N * N by ring]
  gcongr

theorem wm_alg_c {κ N P T G D₃ L₂ : ℝ} (hκ : 0 ≤ κ) (hP : 0 < P) (hT : 0 < T) (hL₂ : 0 < L₂)
    (h3 : G / T ≤ D₃ / L₂) :
    81 * κ / P * ((1 / T) * (6 * N ^ 2 * G)) ≤ 486 * D₃ * (κ * N ^ 2 / (P * L₂)) := by
  have e1 : 81 * κ / P * ((1 / T) * (6 * N ^ 2 * G)) = 486 * (κ * N ^ 2 / P) * (G / T) := by
    field_simp; ring
  have e2 : 486 * D₃ * (κ * N ^ 2 / (P * L₂)) = 486 * (κ * N ^ 2 / P) * (D₃ / L₂) := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

theorem wm_alg_d {N P W z L L₂ Cl : ℝ} (hN : 1 ≤ N) (hP : 0 < P) (hPN : P ≤ N) (hW : 0 ≤ W)
    (hz : 0 < z) (hL₂ : 0 < L₂) (hLC : L₂ ≤ L ^ Cl)
    (h4 : 2 * (1 + 2 * W) * L₂ * P ≤ N) (h6 : 16 * W * L₂ ≤ z) :
    wmEaR N (N / L ^ Cl) z W P ≤ 6 * (N ^ 2 / (P * L₂)) := by
  unfold wmEaR
  have hLC0 : 0 < L ^ Cl := hL₂.trans_le hLC
  have u : N ^ 2 / (P * L₂) = N / P * (N / L₂) := by field_simp
  have hNP : 1 ≤ N / P := by rw [le_div_iff₀ hP]; linarith
  -- three pieces
  have p1 : 2 * N * (1 + 2 * W) ≤ N ^ 2 / (P * L₂) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have p2 : 4 * N * (N / L ^ Cl) / P ≤ 4 * (N ^ 2 / (P * L₂)) := by
    have : N / L ^ Cl ≤ N / L₂ := div_le_div_of_nonneg_left (by linarith) hL₂ hLC
    rw [u]
    have : 4 * N * (N / L ^ Cl) / P = 4 * (N / P) * (N / L ^ Cl) := by ring
    rw [this]
    have : 0 ≤ N / P := by positivity
    nlinarith
  have p3 : 16 * W * N ^ 2 / (P * z) ≤ N ^ 2 / (P * L₂) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ N ^ 2 * P := by positivity
    nlinarith
  have q1 : (N + 1) * ((1 + 2 * (N / L ^ Cl) / P) + 2 * W * (N / (P * z) + 1)) ≤
      2 * N * (1 + 2 * W) + 4 * N * (N / L ^ Cl) / P + 4 * W * N ^ 2 / (P * z) := by
    have h0 : 0 ≤ (1 + 2 * (N / L ^ Cl) / P) + 2 * W * (N / (P * z) + 1) := by positivity
    have : (N + 1) * ((1 + 2 * (N / L ^ Cl) / P) + 2 * W * (N / (P * z) + 1)) ≤
        (2 * N) * ((1 + 2 * (N / L ^ Cl) / P) + 2 * W * (N / (P * z) + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have q2 : (1 + 2 * N / P) * (W * (4 * N / z)) ≤ 12 * W * N ^ 2 / (P * z) := by
    have : 1 + 2 * N / P ≤ 3 * (N / P) := by
      have : 2 * N / P = 2 * (N / P) := by ring
      linarith
    have h0 : 0 ≤ W * (4 * N / z) := by positivity
    refine (mul_le_mul_of_nonneg_right this h0).trans (le_of_eq ?_)
    field_simp; ring
  have : 4 * W * N ^ 2 / (P * z) + 12 * W * N ^ 2 / (P * z) = 16 * W * N ^ 2 / (P * z) := by ring
  linarith

theorem wm_alg_e {κ N P W z Λ L₂ : ℝ} (hκ : 0 ≤ κ) (hN : 1 ≤ N) (hP : 0 < P) (hW : 0 ≤ W)
    (hz : 0 < z) (hΛ : 0 ≤ Λ) (hL₂ : 0 < L₂) (h7 : 544 * W * Λ ^ 5 * L₂ ≤ z) :
    κ * (9 * (16 * W * (N + 1) * N / z) + 4 * (N + 1) ^ 2 * (16 * W / z)) * Λ ^ 5 / P ≤
      κ * N ^ 2 / (P * L₂) := by
  have hc : 9 * (16 * W * (N + 1) * N / z) + 4 * (N + 1) ^ 2 * (16 * W / z) ≤
      544 * W * N ^ 2 / z := by
    have e : 9 * (16 * W * (N + 1) * N / z) + 4 * (N + 1) ^ 2 * (16 * W / z) =
        (144 * W * (N + 1) * N + 64 * W * (N + 1) ^ 2) / z := by field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hz.le
    have : (N + 1) ≤ 2 * N := by linarith
    have h1 : W * (N + 1) * N ≤ W * (2 * N) * N := by gcongr
    have h2 : W * (N + 1) ^ 2 ≤ W * (2 * N) ^ 2 := by gcongr
    nlinarith
  have hΛ5 : 0 ≤ Λ ^ 5 := by positivity
  calc κ * (9 * (16 * W * (N + 1) * N / z) + 4 * (N + 1) ^ 2 * (16 * W / z)) * Λ ^ 5 / P
      ≤ κ * (544 * W * N ^ 2 / z) * Λ ^ 5 / P := by gcongr
    _ = κ * N ^ 2 * (544 * W * Λ ^ 5) / (z * P) := by field_simp
    _ ≤ κ * N ^ 2 * (z / L₂) / (z * P) := by
        gcongr
        rw [le_div_iff₀ hL₂]; linarith
    _ = κ * N ^ 2 / (P * L₂) := by field_simp

end

end Goldbach1745928.V7.Lichtman
