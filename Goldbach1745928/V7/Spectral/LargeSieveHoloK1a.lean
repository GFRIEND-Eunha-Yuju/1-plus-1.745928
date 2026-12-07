import Goldbach1745928.V7.Spectral.LargeSieveL7P3

/-!
# Holomorphic strong large sieve, K1a: P3 for real trig kernels with `0 < θ ≤ 1` (owner: yuju)

Companion of spec1's `p3_trig` (`θ ≥ 1`): with `θ' = ±2θ/c` the floor factor is `≤ 3` and the
`√(3N·8KN/θ'²)` term is `N c √(6K)/θ`, so `‖trigForm‖² ≤ (3/θ) ‖α‖²‖β‖² p3Q`.
-/

open Finset Complex

namespace Goldbach1745928.V7.Spectral.P3

lemma p3_theta_aux_small {K N θ : ℝ} {c : ℕ} (hK : 0 < K) (hN : 0 < N) (hc : 0 < c) (hθ : 0 < θ) :
    Real.sqrt (3 * N * (8 * K * N / (2 * θ / c) ^ 2)) = N * c * Real.sqrt (6 * K) / θ := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have e : 3 * N * (8 * K * N / (2 * θ / c) ^ 2) = (N * c / θ) ^ 2 * (6 * K) := by
    field_simp; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

/-- **P3 for real trig kernels**, `0 < θ ≤ 1`. -/
theorem p3_trig_small (A : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ {N : ℝ}, 20 * ((A : ℝ) + 2) ≤ N → 80 ≤ N →
    ∀ (c : ℕ), 0 < c → ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ {Mu Mv : Finset ℤ},
    (∀ m ∈ Mu, N ≤ m ∧ (m : ℝ) ≤ 2 * N) → (∀ n ∈ Mv, N ≤ n ∧ (n : ℝ) ≤ 2 * N) →
    ∀ (α β : ℤ → ℂ), ∀ f ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)),
    ‖trigForm c θ Mu Mv α β f‖ ^ 2 ≤ 3 / θ *
      ((∑ n ∈ Mv, ‖β n‖ ^ 2) * (∑ m ∈ Mu, ‖α m‖ ^ 2) * p3Q K N A c Mu.card) := by
  obtain ⟨K, hK, h⟩ := p3_full A
  refine ⟨K, hK, ?_⟩
  intro N hNA hN c hc θ hθ hθ1 Mu Mv hMu hMv α β f hf
  have hN0 : 0 < N := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hθ' : 2 * θ / c ≠ 0 := by positivity
  have bnd : ∀ θ'' : ℝ, |θ''| = 2 * θ / c →
      ‖P3form c θ'' Mu Mv α β‖ ^ 2 ≤ 3 / θ *
        ((∑ n ∈ Mv, ‖β n‖ ^ 2) * (∑ m ∈ Mu, ‖α m‖ ^ 2) * p3Q K N A c Mu.card) := by
    intro θ'' habs
    have h0 : θ'' ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; exact hθ' habs.symm
    refine (h hNA hN c hc h0 hMu hMv α β).trans ?_
    have hfl : ((⌊c * |θ''|⌋₊ : ℕ) : ℝ) + 1 ≤ 3 := by
      rw [habs, show (c : ℝ) * (2 * θ / c) = 2 * θ by field_simp]
      have : ⌊2 * θ⌋₊ ≤ 2 := Nat.floor_le_of_le (by push_cast; linarith)
      have : ((⌊2 * θ⌋₊ : ℕ) : ℝ) ≤ 2 := by exact_mod_cast this
      linarith
    have hsq : θ'' ^ 2 = (2 * θ / c) ^ 2 := by rw [← sq_abs, habs]
    rw [hsq, p3_theta_aux_small hK hN0 hc hθ]
    have hS : 0 ≤ (∑ n ∈ Mv, ‖β n‖ ^ 2) * (∑ m ∈ Mu, ‖α m‖ ^ 2) := by positivity
    have hP0 : 0 ≤ (Mu.card : ℝ) * ((c : ℝ) ^ 2 * (3 * N * K * (K * c / N) ^ A)) := by positivity
    have hP1 : 0 ≤ 3 * (3 * N) * (∑ e ∈ c.divisors, (e : ℝ)) := by positivity
    have hP2 : 0 ≤ 6 * (c.divisors.card : ℝ) * (N * c * Real.sqrt (6 * K)) := by positivity
    have hQ : (Mu.card : ℝ) * ((c : ℝ) ^ 2 * (3 * N * K * (K * c / N) ^ A)) +
        (3 * (3 * N) * (∑ e ∈ c.divisors, (e : ℝ)) +
          6 * (c.divisors.card : ℝ) * (N * c * Real.sqrt (6 * K) / θ)) ≤
        p3Q K N A c Mu.card / θ := by
      unfold p3Q
      rw [le_div_iff₀ hθ]
      have e : 6 * (c.divisors.card : ℝ) * (N * c * Real.sqrt (6 * K) / θ) * θ =
          6 * (c.divisors.card : ℝ) * (N * c * Real.sqrt (6 * K)) := by field_simp
      nlinarith
    have hQ0 : 0 ≤ (Mu.card : ℝ) * ((c : ℝ) ^ 2 * (3 * N * K * (K * c / N) ^ A)) +
        (3 * (3 * N) * (∑ e ∈ c.divisors, (e : ℝ)) +
          6 * (c.divisors.card : ℝ) * (N * c * Real.sqrt (6 * K) / θ)) := by
      positivity
    calc _ ≤ 3 * ((∑ n ∈ Mv, ‖β n‖ ^ 2) * (∑ m ∈ Mu, ‖α m‖ ^ 2) * (p3Q K N A c Mu.card / θ)) :=
          mul_le_mul hfl (mul_le_mul_of_nonneg_left hQ hS) (mul_nonneg hS hQ0) (by norm_num)
      _ = _ := by ring
  have b1 := bnd (2 * θ / c) (abs_of_pos (by positivity))
  have b2 := bnd (-(2 * θ / c)) (by rw [abs_neg]; exact abs_of_pos (by positivity))
  rcases hf with rfl | rfl
  · rw [trigForm_cos c hc]
    have := norm_half_sq_le b1 b2 2 (by norm_num) 1 (by simp)
    simpa using this
  · rw [trigForm_sin c hc]
    have := norm_half_sq_le b1 b2 (2 * I) (by simp) (-1) (by simp)
    simpa [sub_eq_add_neg] using this

end Goldbach1745928.V7.Spectral.P3
