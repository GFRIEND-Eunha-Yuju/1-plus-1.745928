import Goldbach1745928.V7.Spectral.Thm102Sep
import Goldbach1745928.V7.Spectral.Thm102UBound

/-!
# Spectral layer, Theorem 10.2: the `c`-side expansion (owner: yuju)

`u_expansion`: for the normalized `c`-slice `u` (smooth, `tsupport u ⊆ (C, 2C]`,
`|u^{(p)}(c)| ≤ B_p (c^{-p})^{1-ε₀}`), `u(c) = ∑_j α_j c^{iωj}` for `c ∈ [C/4, 8C]`, with
`∑_j |α_j| (1+|j|)³ ≤ K (∑_{p<6} B_p) (2C)^{5ε₀}` (`K` absolute, `ω = om`).
-/

noncomputable section

open Complex Set Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma exp_two_ge : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

lemma pow_term_bound5 {u : ℝ → ℂ} {C ε0 Bp x : ℝ} (hC : 1 ≤ C) (hε0 : 0 ≤ ε0) {p : ℕ}
    (hp : p ≤ 5) (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * C)
    (hd : ‖iteratedDeriv p u x‖ ≤ Bp * (x ^ (-(p : ℝ))) ^ (1 - ε0)) :
    ‖(x : ℂ) ^ p * iteratedDeriv p u x‖ ≤ Bp * (2 * C) ^ (5 * ε0) := by
  have hx0 : 0 < x := by linarith
  have hBp : 0 ≤ Bp := by
    have := (norm_nonneg _).trans hd
    exact nonneg_of_mul_nonneg_left this (by positivity)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  calc x ^ p * ‖iteratedDeriv p u x‖ ≤ x ^ p * (Bp * (x ^ (-(p : ℝ))) ^ (1 - ε0)) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = Bp * x ^ ((p : ℝ) * ε0) := by
        rw [← Real.rpow_mul hx0.le, ← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hx0]
        congr 2; ring
    _ ≤ Bp * (2 * C) ^ (5 * ε0) := by
        apply mul_le_mul_of_nonneg_left _ hBp
        calc x ^ ((p : ℝ) * ε0) ≤ (2 * C) ^ ((p : ℝ) * ε0) :=
              Real.rpow_le_rpow hx0.le hx2 (by positivity)
          _ ≤ (2 * C) ^ (5 * ε0) := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith)
              have : (p : ℝ) ≤ 5 := by exact_mod_cast hp
              nlinarith

lemma two_pi_div_ten (k : ℤ) : 2 * Real.pi * (k : ℝ) / 10 = om * k := by
  unfold om; ring

theorem u_expansion : ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) u →
    ∀ (C ε0 : ℝ), 1 ≤ C → 0 ≤ ε0 → tsupport u ⊆ Ioc C (2 * C) →
    ∀ (B : ℕ → ℝ), (∀ (p : ℕ) (c : ℝ), 0 < c →
      ‖iteratedDeriv p u c‖ ≤ B p * (c ^ (-(p : ℝ))) ^ (1 - ε0)) →
    ∃ α : ℤ → ℂ,
      (∀ c, C / 4 ≤ c → c ≤ 8 * C →
        HasSum (fun j : ℤ => α j * eT (om * j) c) (u c)) ∧
      Summable (fun j : ℤ => ‖α j‖ * (1 + |(j : ℝ)|) ^ 3) ∧
      ∑' j : ℤ, ‖α j‖ * (1 + |(j : ℝ)|) ^ 3 ≤
        K * ((∑ p ∈ range 6, B p) * (2 * C) ^ (5 * ε0)) := by
  obtain ⟨Kw, hKw, hW⟩ := windowed_expansion
  refine ⟨Kw, hKw, fun u hu C ε0 hC hε0 hs B hd => ?_⟩
  have hBn : ∀ p, 0 ≤ B p := by
    intro p
    have := (norm_nonneg _).trans (hd p 1 one_pos)
    simpa using this
  have hE : 0 ≤ (2 * C) ^ (5 * ε0) := by positivity
  set A := (∑ p ∈ range 6, B p) * (2 * C) ^ (5 * ε0) with hA
  have hbd : ∀ x, Real.exp (Real.log C + 1 - 4) ≤ x → x ≤ Real.exp (Real.log C + 1 + 4) →
      ∀ p : ℕ, p ≤ 5 → ‖(x : ℂ) ^ p * iteratedDeriv p u x‖ ≤ A := by
    intro x hx1 _ p hp
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx1
    by_cases hx : x ∈ tsupport u
    · obtain ⟨h1, h2⟩ := hs hx
      refine (pow_term_bound5 hC hε0 hp (by linarith) h2 (hd p x hx0)).trans ?_
      rw [hA]
      apply mul_le_mul_of_nonneg_right _ hE
      exact Finset.single_le_sum (f := B) (fun i _ => hBn i)
        (Finset.mem_range.mpr (by omega))
    · rw [iteratedDeriv_eq_zero_of_not_mem_tsupport hx, mul_zero, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun i _ => hBn i) hE
  obtain ⟨α, h1, h2, h3⟩ := hW u hu (Real.log C + 1) A hbd
  refine ⟨α, ?_, h2, h3⟩
  intro c hc1 hc2
  have hC0 : 0 < C := by linarith
  have e1 : Real.exp (Real.log C + 1 - 3) = C * Real.exp (-2) := by
    rw [show Real.log C + 1 - 3 = Real.log C + (-2) by ring, Real.exp_add, Real.exp_log hC0]
  have e2 : Real.exp (Real.log C + 1 + 3) = C * Real.exp 4 := by
    rw [show Real.log C + 1 + 3 = Real.log C + 4 by ring, Real.exp_add, Real.exp_log hC0]
  have hm2 : Real.exp (-2) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) exp_two_ge
  have h4 : (8 : ℝ) ≤ Real.exp 4 := by
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [exp_two_ge]
  have := h1 c (by rw [e1]; nlinarith) (by rw [e2]; nlinarith)
  simpa only [two_pi_div_ten] using this

end Thm102S

end Goldbach1745928.V7.Spectral
