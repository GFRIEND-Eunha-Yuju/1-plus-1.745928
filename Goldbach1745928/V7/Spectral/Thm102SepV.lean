import Goldbach1745928.V7.Spectral.Thm102SepU

/-!
# Spectral layer, Theorem 10.2: the frequency-side expansion (owner: yuju)

`v_expansion`: for `v` continuous, `|v| ≤ 1`, `tsupport v ⊆ [-2D, 2D]`, `sgn = ±1`, `Ξ > 0`
and `Λ ≥ 1` with `81·Ξ·4πD ≤ Λ`: `v̂(sgn ξ) = ∑_k β_k ξ^{iωk}` for `ξ ∈ [Ξ/16, 8Ξ]`, with
`∑_k |β_k| (1+|k|)³ ≤ K D Λ⁵` (`K` absolute).
-/

noncomputable section

open Complex Set Finset MeasureTheory

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma ft_neg (v : ℝ → ℂ) (ξ : ℝ) : Thm102P.ft v (-ξ) = Thm102P.ft (fun t => v (-t)) ξ := by
  unfold Thm102P.ft
  rw [← integral_neg_eq_self (fun t : ℝ => v t * eAdd (-(-ξ * t))) volume]
  congr 1; funext t
  congr 2; ring

lemma ft_sgn (v : ℝ → ℂ) (hv : Continuous v) {D : ℝ} (hs : tsupport v ⊆ Icc (-(2 * D)) (2 * D))
    (hv1 : ∀ t, ‖v t‖ ≤ 1) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ v' : ℝ → ℂ, Continuous v' ∧ tsupport v' ⊆ Icc (-(2 * D)) (2 * D) ∧
      (∀ t, ‖v' t‖ ≤ 1) ∧ ∀ ξ, Thm102P.ft v ((sgn : ℝ) * ξ) = Thm102P.ft v' ξ := by
  rcases hsgn with h | h
  · exact ⟨v, hv, hs, hv1, fun ξ => by simp [h]⟩
  · refine ⟨fun t => v (-t), hv.comp continuous_neg, ?_, fun t => hv1 _, fun ξ => ?_⟩
    · intro t ht
      have := tsupport_comp_subset_preimage v continuous_neg ht
      obtain ⟨h1, h2⟩ := hs this
      exact ⟨by linarith, by linarith⟩
    · rw [h]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]; exact ft_neg v ξ

lemma exp_ge_of_quad {x y : ℝ} (hx : 0 ≤ x) (h : y ≤ (1 + x + x ^ 2 / 2) ^ 2) :
    y ≤ Real.exp (2 * x) := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
  rw [this]
  have h0 : 0 ≤ 1 + x + x ^ 2 / 2 := by positivity
  nlinarith

theorem v_expansion : ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : ℝ → ℂ), Continuous v → ∀ D : ℝ, 0 ≤ D →
    tsupport v ⊆ Icc (-(2 * D)) (2 * D) → (∀ t, ‖v t‖ ≤ 1) →
    ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) → ∀ Ξ Λ : ℝ, 0 < Ξ → 1 ≤ Λ →
      81 * Ξ * (4 * Real.pi * D) ≤ Λ →
    ∃ β : ℤ → ℂ,
      (∀ ξ, Ξ / 16 ≤ ξ → ξ ≤ 8 * Ξ →
        HasSum (fun k : ℤ => β k * eT (om * k) ξ) (Thm102P.ft v ((sgn : ℝ) * ξ))) ∧
      Summable (fun k : ℤ => ‖β k‖ * (1 + |(k : ℝ)|) ^ 3) ∧
      ∑' k : ℤ, ‖β k‖ * (1 + |(k : ℝ)|) ^ 3 ≤ K * (D * Λ ^ 5) := by
  obtain ⟨Kw, hKw, hW⟩ := windowed_expansion
  refine ⟨4 * Kw, by positivity, fun v hv D hD hs hv1 sgn hsgn Ξ Λ hΞ hΛ hΞΛ => ?_⟩
  obtain ⟨v', hv', hs', hv1', hft⟩ := ft_sgn v hv hs hv1 sgn hsgn
  obtain ⟨hc, hder⟩ := ft_deriv_bound hv' hD hs' hv1'
  set ℓ0 := Real.log Ξ - 1 / 2 with hℓ0
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he4 : Real.exp 4 ≤ 81 := by
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have := Real.exp_pos 1
    nlinarith [pow_le_pow_left₀ this.le he3 4]
  have hup : Real.exp (ℓ0 + 4) ≤ 81 * Ξ := by
    rw [hℓ0, show Real.log Ξ - 1 / 2 + 4 = Real.log Ξ + (7 / 2) by ring, Real.exp_add,
      Real.exp_log hΞ]
    have : Real.exp (7 / 2) ≤ Real.exp 4 := Real.exp_le_exp.2 (by norm_num)
    nlinarith
  have hbd : ∀ x, Real.exp (ℓ0 - 4) ≤ x → x ≤ Real.exp (ℓ0 + 4) →
      ∀ p : ℕ, p ≤ 5 → ‖(x : ℂ) ^ p * iteratedDeriv p (Thm102P.ft v') x‖ ≤ 4 * D * Λ ^ 5 := by
    intro x hx1 hx2 p hp
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx1
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have hxl : x * (4 * Real.pi * D) ≤ Λ := by
      have : x * (4 * Real.pi * D) ≤ 81 * Ξ * (4 * Real.pi * D) :=
        mul_le_mul_of_nonneg_right (hx2.trans hup) (by positivity)
      linarith
    calc x ^ p * ‖iteratedDeriv p (Thm102P.ft v') x‖
        ≤ x ^ p * ((4 * Real.pi * D) ^ p * (4 * D)) :=
          mul_le_mul_of_nonneg_left (hder p x) (by positivity)
      _ = (x * (4 * Real.pi * D)) ^ p * (4 * D) := by rw [mul_pow]; ring
      _ ≤ Λ ^ p * (4 * D) := by gcongr
      _ ≤ Λ ^ 5 * (4 * D) := by gcongr
      _ = 4 * D * Λ ^ 5 := by ring
  obtain ⟨β, h1, h2, h3⟩ := hW (Thm102P.ft v') hc ℓ0 (4 * D * Λ ^ 5) hbd
  refine ⟨β, ?_, h2, h3.trans (le_of_eq (by ring))⟩
  intro ξ hξ1 hξ2
  rw [hft]
  have e1 : Real.exp (ℓ0 - 3) = Ξ / Real.exp (7 / 2) := by
    rw [hℓ0, show Real.log Ξ - 1 / 2 - 3 = Real.log Ξ - 7 / 2 by ring, Real.exp_sub,
      Real.exp_log hΞ]
  have e2 : Real.exp (ℓ0 + 3) = Ξ * Real.exp (5 / 2) := by
    rw [hℓ0, show Real.log Ξ - 1 / 2 + 3 = Real.log Ξ + 5 / 2 by ring, Real.exp_add,
      Real.exp_log hΞ]
  have h16 : (16 : ℝ) ≤ Real.exp (7 / 2) := by
    have := exp_ge_of_quad (x := 7 / 4) (y := 16) (by norm_num) (by norm_num)
    rwa [show 2 * (7 / 4 : ℝ) = 7 / 2 by norm_num] at this
  have h8 : (8 : ℝ) ≤ Real.exp (5 / 2) := by
    have := exp_ge_of_quad (x := 5 / 4) (y := 8) (by norm_num) (by norm_num)
    rwa [show 2 * (5 / 4 : ℝ) = 5 / 2 by norm_num] at this
  have a1 : Real.exp (ℓ0 - 3) ≤ ξ := by
    rw [e1, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have a2 : ξ ≤ Real.exp (ℓ0 + 3) := by rw [e2]; nlinarith
  simpa only [two_pi_div_ten] using h1 ξ a1 a2

end Thm102S

end Goldbach1745928.V7.Spectral
