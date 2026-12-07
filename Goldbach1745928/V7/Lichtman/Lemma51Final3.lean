import Goldbach1745928.V7.Lichtman.Lemma51Final2

/-!
# Lemma 5.1, step E (part 3): the `x`-power bookkeeping in terms of `u = x^{ε/1000}`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

/-- `T³ Φ u^{7000} ≤ A₃ u^{550}`. -/
theorem Phi_bound {u T A1 E G c₀ Xe Cst K₂ xε nsd A2 Zr : ℝ} (hu : 1 ≤ u)
    (hT0 : 0 ≤ T) (hT : T ≤ A1 * u ^ 3) (hE0 : 0 ≤ E) (hE : E ≤ u ^ 10) (hG0 : 0 ≤ G)
    (hG : G * u ^ 7000 ≤ c₀) (hc₀ : 0 ≤ c₀) (hXe0 : 0 ≤ Xe) (hXe : Xe ≤ 455 * u ^ 16)
    (hCst : 0 ≤ Cst) (hK₂ : 0 ≤ K₂) (hxε0 : 0 ≤ xε) (hxε : xε ≤ u ^ 1000) (hn0 : 0 ≤ nsd)
    (hn : nsd ≤ A2 * u ^ 4) (hZr0 : 0 ≤ Zr) (hZr : Zr * u ^ 14000 ≤ 1) :
    T ^ 3 * (8112 * T * E * G + 4 * (Cst * Xe *
        Real.sqrt (2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr))) * u ^ 7000 ≤
      A1 ^ 3 * (8112 * A1 * c₀ + 1820 * Cst * Real.sqrt (2560 * K₂ * c₀ ^ 2 * A1 ^ 5 * A2)) *
        u ^ 550 := by
  have hu0 : 0 < u := by linarith
  have hA1 : 0 ≤ A1 := by
    by_contra h; push Not at h
    have : A1 * u ^ 3 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hA2 : 0 ≤ A2 := by
    by_contra h; push Not at h
    have : A2 * u ^ 4 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have upow : ∀ m n : ℕ, m ≤ n → u ^ m ≤ u ^ n := fun m n h => pow_le_pow_right₀ hu h
  -- (a)
  have ha : 8112 * T * E * G * u ^ 7000 ≤ 8112 * A1 * c₀ * u ^ 541 := by
    calc 8112 * T * E * G * u ^ 7000 = 8112 * T * E * (G * u ^ 7000) := by ring
      _ ≤ 8112 * (A1 * u ^ 3) * u ^ 10 * c₀ := by gcongr
      _ = 8112 * A1 * c₀ * u ^ 13 := by ring
      _ ≤ 8112 * A1 * c₀ * u ^ 541 := mul_le_mul_of_nonneg_left (upow 13 541 (by norm_num)) (by positivity)
  -- (b)
  set c' := 2560 * K₂ * c₀ ^ 2 * A1 ^ 5 * A2
  have hc' : 0 ≤ c' := by positivity
  have hin : 2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr * u ^ 14000 ≤
      (Real.sqrt c' * u ^ 525) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc', ← pow_mul]
    have hT5 : T ^ 5 ≤ (A1 * u ^ 3) ^ 5 := pow_le_pow_left₀ hT0 hT 5
    have hE3 : E ^ 3 ≤ (u ^ 10) ^ 3 := pow_le_pow_left₀ hE0 hE 3
    calc 2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr * u ^ 14000
        = 2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * (Zr * u ^ 14000) := by ring
      _ ≤ 2560 * K₂ * c₀ ^ 2 * (A1 * u ^ 3) ^ 5 * (u ^ 10) ^ 3 * u ^ 1000 * (A2 * u ^ 4) * 1 := by
        gcongr
      _ = c' * u ^ 1049 := by simp only [c']; ring
      _ ≤ c' * u ^ (525 * 2) := mul_le_mul_of_nonneg_left (upow _ _ (by norm_num)) hc'
  have hsq : Real.sqrt (2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr) * u ^ 7000 ≤
      Real.sqrt c' * u ^ 525 := by
    have e : Real.sqrt (2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr) * u ^ 7000 =
        Real.sqrt (2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr * u ^ 14000) := by
      rw [show (14000 : ℕ) = 7000 * 2 by norm_num, pow_mul]
      rw [Real.sqrt_mul' (2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr) (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [e]
    calc _ ≤ Real.sqrt ((Real.sqrt c' * u ^ 525) ^ 2) := Real.sqrt_le_sqrt hin
      _ = _ := Real.sqrt_sq (by positivity)
  have hb : 4 * (Cst * Xe * Real.sqrt (2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr)) *
      u ^ 7000 ≤ 1820 * Cst * Real.sqrt c' * u ^ 541 := by
    calc _ = 4 * Cst * Xe * (Real.sqrt (2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr) *
          u ^ 7000) := by ring
      _ ≤ 4 * Cst * (455 * u ^ 16) * (Real.sqrt c' * u ^ 525) := by gcongr
      _ = 1820 * Cst * Real.sqrt c' * u ^ 541 := by ring
  have hT3 : T ^ 3 ≤ A1 ^ 3 * u ^ 9 := by
    calc T ^ 3 ≤ (A1 * u ^ 3) ^ 3 := pow_le_pow_left₀ hT0 hT 3
      _ = A1 ^ 3 * u ^ 9 := by ring
  have hsum : (8112 * T * E * G + 4 * (Cst * Xe *
        Real.sqrt (2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr))) * u ^ 7000 ≤
      (8112 * A1 * c₀ + 1820 * Cst * Real.sqrt c') * u ^ 541 := by
    have := add_le_add ha hb
    linarith
  have hΦ0 : 0 ≤ (8112 * T * E * G + 4 * (Cst * Xe *
        Real.sqrt (2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr))) * u ^ 7000 := by
    positivity
  calc T ^ 3 * (8112 * T * E * G + 4 * (Cst * Xe *
        Real.sqrt (2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr))) * u ^ 7000
      = T ^ 3 * ((8112 * T * E * G + 4 * (Cst * Xe *
        Real.sqrt (2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr))) * u ^ 7000) := by ring
    _ ≤ (A1 ^ 3 * u ^ 9) * ((8112 * A1 * c₀ + 1820 * Cst * Real.sqrt c') * u ^ 541) :=
        mul_le_mul hT3 hsum hΦ0 (by positivity)
    _ = _ := by ring

end

end Goldbach1745928.V7.Lichtman
