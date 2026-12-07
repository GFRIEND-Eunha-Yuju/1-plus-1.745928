import Goldbach1745928.V7.Spectral.LargeSieveP3Pieces

/-!
# L7b: P3 for the real kernels `cos(4πθ√m√n/c)` and `sin(4πθ√m√n/c)`, `θ ≥ 1` (spec1)

`cos y = (e(y/2π) + e(−y/2π))/2`, `sin y = (e(y/2π) − e(−y/2π))/(2i)`, so `p3_full` with
`θ' = ±2θ/c` (loss `⌊2θ⌋ + 1 ≤ 3θ`) bounds both.
-/

open Finset Complex

namespace Goldbach1745928.V7.Spectral.P3

/-- `∑_{m ∈ Mu} ∑_{n ∈ Mv} α_m β_n S(m,n;c) f(4πθ√m√n/c)`. -/
noncomputable def trigForm (c : ℕ) (θ : ℝ) (Mu Mv : Finset ℤ) (α β : ℤ → ℂ) (f : ℝ → ℝ) : ℂ :=
  ∑ m ∈ Mu, ∑ n ∈ Mv, α m * β n * kloosterman m n c *
    (f (4 * Real.pi * θ * Real.sqrt m * Real.sqrt n / c) : ℂ)

lemma eAdd_arg (c : ℕ) (θ s y : ℝ) (_hc : (c : ℝ) ≠ 0) (hy : y = 4 * Real.pi * θ * s / c) :
    eAdd (2 * θ / c * s) = Complex.exp (y * I) ∧ eAdd (-(2 * θ / c) * s) = Complex.exp (-(y * I)) := by
  unfold eAdd
  constructor <;> congr 1 <;> rw [hy] <;> push_cast <;> field_simp <;> ring

lemma trigForm_cos (c : ℕ) (hc : 0 < c) (θ : ℝ) (Mu Mv : Finset ℤ) (α β : ℤ → ℂ) :
    trigForm c θ Mu Mv α β Real.cos =
      (P3form c (2 * θ / c) Mu Mv α β + P3form c (-(2 * θ / c)) Mu Mv α β) / 2 := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold trigForm P3form
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun n _ => ?_
  obtain ⟨e1, e2⟩ := eAdd_arg c θ (Real.sqrt m * Real.sqrt n)
    (4 * Real.pi * θ * Real.sqrt m * Real.sqrt n / c) hc' (by ring)
  rw [mul_assoc (2 * θ / c), mul_assoc (-(2 * θ / c)), e1, e2, Complex.ofReal_cos,
    Complex.cos]
  ring_nf

lemma trigForm_sin (c : ℕ) (hc : 0 < c) (θ : ℝ) (Mu Mv : Finset ℤ) (α β : ℤ → ℂ) :
    trigForm c θ Mu Mv α β Real.sin =
      (P3form c (2 * θ / c) Mu Mv α β - P3form c (-(2 * θ / c)) Mu Mv α β) / (2 * I) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold trigForm P3form
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun n _ => ?_
  obtain ⟨e1, e2⟩ := eAdd_arg c θ (Real.sqrt m * Real.sqrt n)
    (4 * Real.pi * θ * Real.sqrt m * Real.sqrt n / c) hc' (by ring)
  rw [mul_assoc (2 * θ / c), mul_assoc (-(2 * θ / c)), e1, e2, Complex.ofReal_sin,
    Complex.sin]
  simp only [div_eq_mul_inv, mul_inv, Complex.inv_I]
  ring_nf

lemma norm_half_sq_le {a b : ℂ} {B : ℝ} (ha : ‖a‖ ^ 2 ≤ B) (hb : ‖b‖ ^ 2 ≤ B) (w : ℂ)
    (hw : ‖w‖ = 2) (s : ℂ) (hs : ‖s‖ = 1) : ‖(a + s * b) / w‖ ^ 2 ≤ B := by
  have hB : 0 ≤ B := (sq_nonneg _).trans ha
  have h1 : ‖a‖ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le ha
  have h2 : ‖b‖ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hb
  have : ‖(a + s * b) / w‖ ≤ Real.sqrt B := by
    rw [norm_div, hw, div_le_iff₀ (by norm_num)]
    calc ‖a + s * b‖ ≤ ‖a‖ + ‖s‖ * ‖b‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ Real.sqrt B * 2 := by rw [hs]; linarith
  calc ‖(a + s * b) / w‖ ^ 2 ≤ Real.sqrt B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = B := Real.sq_sqrt hB

/-- The P3 error-plus-main quantity for `θ ≥ 1` (`K` the P3 constant). -/
noncomputable def p3Q (K N : ℝ) (A c L : ℕ) : ℝ :=
  (L : ℝ) * ((c : ℝ) ^ 2 * (3 * N * K * (K * c / N) ^ A)) +
    (9 * N * (∑ e ∈ c.divisors, (e : ℝ)) + 6 * (c.divisors.card : ℝ) * (N * c * Real.sqrt (6 * K)))

lemma p3_theta_aux {K N θ : ℝ} {c : ℕ} (hK : 0 < K) (hN : 0 < N) (hc : 0 < c) (hθ : 1 ≤ θ) :
    Real.sqrt (3 * N * (8 * K * N / (2 * θ / c) ^ 2)) ≤ N * c * Real.sqrt (6 * K) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have e : 3 * N * (8 * K * N / (2 * θ / c) ^ 2) = (N * c / θ) ^ 2 * (6 * K) := by
    field_simp; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  gcongr
  exact div_le_self (by positivity) hθ

/-- **P3 for real trig kernels**, `θ ≥ 1`. -/
theorem p3_trig (A : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ {N : ℝ}, 20 * ((A : ℝ) + 2) ≤ N → 80 ≤ N →
    ∀ (c : ℕ), 0 < c → ∀ {θ : ℝ}, 1 ≤ θ → ∀ {Mu Mv : Finset ℤ},
    (∀ m ∈ Mu, N ≤ m ∧ (m : ℝ) ≤ 2 * N) → (∀ n ∈ Mv, N ≤ n ∧ (n : ℝ) ≤ 2 * N) →
    ∀ (α β : ℤ → ℂ), ∀ f ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)),
    ‖trigForm c θ Mu Mv α β f‖ ^ 2 ≤ 3 * θ *
      ((∑ n ∈ Mv, ‖β n‖ ^ 2) * (∑ m ∈ Mu, ‖α m‖ ^ 2) * p3Q K N A c Mu.card) := by
  obtain ⟨K, hK, h⟩ := p3_full A
  refine ⟨K, hK, ?_⟩
  intro N hNA hN c hc θ hθ Mu Mv hMu hMv α β f hf
  have hN0 : 0 < N := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hθ' : 2 * θ / c ≠ 0 := by positivity
  have bnd : ∀ θ'' : ℝ, |θ''| = 2 * θ / c →
      ‖P3form c θ'' Mu Mv α β‖ ^ 2 ≤ 3 * θ *
        ((∑ n ∈ Mv, ‖β n‖ ^ 2) * (∑ m ∈ Mu, ‖α m‖ ^ 2) * p3Q K N A c Mu.card) := by
    intro θ'' habs
    have h0 : θ'' ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; exact hθ' habs.symm
    refine (h hNA hN c hc h0 hMu hMv α β).trans ?_
    have hfl : ((⌊c * |θ''|⌋₊ : ℕ) : ℝ) + 1 ≤ 3 * θ := by
      rw [habs, show (c : ℝ) * (2 * θ / c) = 2 * θ by field_simp]
      have := Nat.floor_le (show 0 ≤ 2 * θ by linarith)
      linarith
    have hsq : θ'' ^ 2 = (2 * θ / c) ^ 2 := by rw [← sq_abs, habs]
    rw [hsq]
    have hs := p3_theta_aux hK hN0 hc hθ
    have hS : 0 ≤ (∑ n ∈ Mv, ‖β n‖ ^ 2) * (∑ m ∈ Mu, ‖α m‖ ^ 2) := by positivity
    have hQ : (Mu.card : ℝ) * ((c : ℝ) ^ 2 * (3 * N * K * (K * c / N) ^ A)) +
        (3 * (3 * N) * (∑ e ∈ c.divisors, (e : ℝ)) +
          6 * (c.divisors.card : ℝ) * Real.sqrt (3 * N * (8 * K * N / (2 * θ / c) ^ 2))) ≤
        p3Q K N A c Mu.card := by
      unfold p3Q
      have : (0 : ℝ) ≤ 6 * (c.divisors.card : ℝ) := by positivity
      nlinarith
    have hQ0 : 0 ≤ (Mu.card : ℝ) * ((c : ℝ) ^ 2 * (3 * N * K * (K * c / N) ^ A)) +
        (3 * (3 * N) * (∑ e ∈ c.divisors, (e : ℝ)) +
          6 * (c.divisors.card : ℝ) * Real.sqrt (3 * N * (8 * K * N / (2 * θ / c) ^ 2))) := by
      positivity
    exact mul_le_mul hfl (mul_le_mul_of_nonneg_left hQ hS) (mul_nonneg hS hQ0) (by linarith)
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
