import Goldbach1745928.V7.Lichtman.Lemma51Glue

/-!
# Lemma 5.1: exponent facts deriving the hypotheses of `final_step` from those of Lemma 5.1
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

theorem rpow_pow_nat {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (n : ℕ) : (x ^ a) ^ n = x ^ (a * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

/-- `τ(m) ≤ A₁ x^{3η}` for `m ≤ 100x²`. -/
theorem tau_const2 {η : ℝ} (hη : 0 < η) :
    ∃ A1 : ℝ, 0 ≤ A1 ∧ ∀ x : ℝ, 1 ≤ x → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 100 * x ^ 2 →
      (m.divisors.card : ℝ) ≤ A1 * (x ^ η) ^ 3 := by
  obtain ⟨C, hC, hb⟩ :=
    MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.fouvryTau_le_const_rpow
    (k := 2) (by norm_num) (ε := 3 * η / 2) (by positivity)
  refine ⟨C * 100 ^ (3 * η / 2), by positivity, fun x hx m hm hmx => ?_⟩
  have h := hb m hm
  rw [MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.fouvryTau_two] at h
  refine h.trans ?_
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hx0 : 0 ≤ x := by linarith
  calc C * (m : ℝ) ^ (3 * η / 2) ≤ C * (100 * x ^ 2) ^ (3 * η / 2) := by gcongr
    _ = C * 100 ^ (3 * η / 2) * (x ^ η) ^ 3 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), rpow_pow_nat hx0, ← Real.rpow_natCast x 2,
          ← Real.rpow_mul hx0]
        push_cast; ring_nf

/-- `NR²S/M · x^{7ε} ≤ c₀` from (5.1) and `x ≤ c₀NM`. -/
theorem G_bound {N M R S x c₀ ε : ℝ} (hN : 0 < N) (hM : 0 < M) (hR : 0 < R) (hS : 0 < S)
    (hx : 0 < x) (hxNM : x ≤ c₀ * (N * M)) (h51 : N ^ 2 * R ^ 2 * S < x ^ (1 - 7 * ε)) :
    N * R ^ 2 * S / M * x ^ (7 * ε) ≤ c₀ := by
  have hxx : x ^ (1 - 7 * ε) * x ^ (7 * ε) = x := by
    rw [← Real.rpow_add hx]; simp
  have h1 : N * R ^ 2 * S / M * x ^ (7 * ε) * x = N ^ 2 * R ^ 2 * S * x ^ (7 * ε) * (x / (N * M)) := by
    field_simp
  have h2 : x / (N * M) ≤ c₀ := by rw [div_le_iff₀ (by positivity)]; exact hxNM
  have h3 : N ^ 2 * R ^ 2 * S * x ^ (7 * ε) ≤ x := by
    calc N ^ 2 * R ^ 2 * S * x ^ (7 * ε) ≤ x ^ (1 - 7 * ε) * x ^ (7 * ε) :=
          mul_le_mul_of_nonneg_right h51.le (by positivity)
      _ = x := hxx
  have : N * R ^ 2 * S / M * x ^ (7 * ε) * x ≤ c₀ * x := by
    rw [h1]
    calc _ ≤ x * (x / (N * M)) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ x * c₀ := mul_le_mul_of_nonneg_left h2 hx.le
      _ = c₀ * x := by ring
  exact le_of_mul_le_mul_right this hx

/-- `H ≤ S` and `(N/Q)·H ≤ S`. -/
theorem H_bounds {N M Q R S x c₀ ε H : ℝ} (hN : 0 < N) (hM : 0 < M) (hQ : 0 < Q) (hR : 0 < R)
    (hS : 0 < S) (hx : 1 ≤ x) (hε : 0 ≤ ε) (hc : c₀ ≤ x ^ (6 * ε))
    (hG : N * R ^ 2 * S / M * x ^ (7 * ε) ≤ c₀) (hQN : Q < N / x ^ ε)
    (hH : H ≤ x ^ (ε / 100) * Q * R ^ 2 * S ^ 2 / M) :
    H ≤ S ∧ N / Q * H ≤ S := by
  have hx0 : 0 < x := by linarith
  set G := N * R ^ 2 * S / M
  have hG0 : 0 ≤ G := by positivity
  have hE : x ^ (ε / 100) ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hx7 : x ^ (7 * ε) = x ^ ε * x ^ (6 * ε) := by rw [← Real.rpow_add hx0]; ring_nf
  -- `x^{ε/100} G ≤ 1`
  have hEG : x ^ (ε / 100) * G ≤ 1 := by
    have h1 : x ^ ε * G * x ^ (6 * ε) ≤ x ^ (6 * ε) := by
      calc x ^ ε * G * x ^ (6 * ε) = G * x ^ (7 * ε) := by rw [hx7]; ring
        _ ≤ c₀ := hG
        _ ≤ _ := hc
    have h2 : x ^ ε * G ≤ 1 := by
      have h1' : x ^ ε * G * x ^ (6 * ε) ≤ 1 * x ^ (6 * ε) := by linarith
      exact le_of_mul_le_mul_right h1' (by positivity)
    calc x ^ (ε / 100) * G ≤ x ^ ε * G := mul_le_mul_of_nonneg_right hE hG0
      _ ≤ 1 := h2
  have hNQ : N / Q * H ≤ S := by
    have : N / Q * (x ^ (ε / 100) * Q * R ^ 2 * S ^ 2 / M) = S * (x ^ (ε / 100) * G) := by
      simp only [G]; field_simp
    rcases le_total 0 H with h0 | h0
    · calc N / Q * H ≤ N / Q * (x ^ (ε / 100) * Q * R ^ 2 * S ^ 2 / M) := by gcongr
        _ = S * (x ^ (ε / 100) * G) := this
        _ ≤ S * 1 := by gcongr
        _ = S := mul_one S
    · have : N / Q * H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      linarith
  refine ⟨?_, hNQ⟩
  have hNQ1 : 1 ≤ N / Q := by
    have : N / x ^ ε ≤ N := div_le_self hN.le (Real.one_le_rpow hx hε)
    rw [le_div_iff₀ hQ]; linarith
  rcases le_total 0 H with h0 | h0
  · nlinarith
  · linarith

end

end Goldbach1745928.V7.Lichtman
