import Goldbach1745928.V7.Spectral.Thm102Norm
import Goldbach1745928.V7.Spectral.Thm102Euler

/-!
# Spectral layer, Theorem 10.2: Euler-operator bounds for the `c`-slice (owner: yuju)

For `u` smooth with `tsupport u ⊆ (C, 2C]`, `C ≥ 1`, and
`|u^{(p)}(c)| ≤ B_p (c^{-p})^{1-ε₀}`: `|θ⁴u(x)| ≤ 7 (B₁+B₂+B₃+B₄) (2C)^{4ε₀}` for `x > 0`
(`u_euler4_bound`), and `|u(x)| ≤ B₀` (`u_sup_bound`).
-/

noncomputable section

open Complex Set

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma iteratedDeriv_eq_zero_of_not_mem_tsupport {u : ℝ → ℂ} {x : ℝ} (hx : x ∉ tsupport u)
    (p : ℕ) : iteratedDeriv p u x = 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have : iteratedFDeriv ℝ p u x = 0 := by
    by_contra h
    exact hx (support_iteratedFDeriv_subset p (Function.mem_support.mpr h))
  rw [this]; rfl

lemma pow_term_bound {u : ℝ → ℂ} {C ε0 Bp x : ℝ} (hC : 1 ≤ C) (hε0 : 0 ≤ ε0) {p : ℕ}
    (hp : p ≤ 4) (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * C)
    (hd : ‖iteratedDeriv p u x‖ ≤ Bp * (x ^ (-(p : ℝ))) ^ (1 - ε0)) :
    ‖(x : ℂ) ^ p * iteratedDeriv p u x‖ ≤ Bp * (2 * C) ^ (4 * ε0) := by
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
    _ ≤ Bp * (2 * C) ^ (4 * ε0) := by
        apply mul_le_mul_of_nonneg_left _ hBp
        calc x ^ ((p : ℝ) * ε0) ≤ (2 * C) ^ ((p : ℝ) * ε0) :=
              Real.rpow_le_rpow hx0.le hx2 (by positivity)
          _ ≤ (2 * C) ^ (4 * ε0) := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith)
              have : (p : ℝ) ≤ 4 := by exact_mod_cast hp
              nlinarith

theorem u_euler4_bound {u : ℝ → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) {C ε0 : ℝ} (hC : 1 ≤ C)
    (hε0 : 0 ≤ ε0) (hs : tsupport u ⊆ Ioc C (2 * C)) {B : ℕ → ℝ}
    (hd : ∀ (p : ℕ) (c : ℝ), 0 < c → ‖iteratedDeriv p u c‖ ≤ B p * (c ^ (-(p : ℝ))) ^ (1 - ε0))
    (x : ℝ) :
    ‖(eulerOp^[4] u) x‖ ≤ 7 * (B 1 + B 2 + B 3 + B 4) * (2 * C) ^ (4 * ε0) := by
  have hBn : ∀ p, 0 ≤ B p := by
    intro p
    have := (norm_nonneg _).trans (hd p 1 one_pos)
    simpa using this
  have hE : 0 ≤ (2 * C) ^ (4 * ε0) := by positivity
  rw [eulerOp_four hu x]
  by_cases hx : x ∈ tsupport u
  · obtain ⟨h1, h2⟩ := hs hx
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have t1 := pow_term_bound (p := 1) hC hε0 (by norm_num) hx1 h2 (hd 1 x hx0)
    have t2 := pow_term_bound (p := 2) hC hε0 (by norm_num) hx1 h2 (hd 2 x hx0)
    have t3 := pow_term_bound (p := 3) hC hε0 (by norm_num) hx1 h2 (hd 3 x hx0)
    have t4 := pow_term_bound (p := 4) hC hε0 (by norm_num) hx1 h2 (hd 4 x hx0)
    rw [pow_one] at t1
    calc _ ≤ ‖(x : ℂ) * iteratedDeriv 1 u x‖ + 7 * ‖(x : ℂ) ^ 2 * iteratedDeriv 2 u x‖ +
          6 * ‖(x : ℂ) ^ 3 * iteratedDeriv 3 u x‖ + ‖(x : ℂ) ^ 4 * iteratedDeriv 4 u x‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)) le_rfl)
          · rw [mul_assoc, norm_mul]; norm_num
          · rw [mul_assoc, norm_mul]; norm_num
      _ ≤ _ := by nlinarith [hBn 1, hBn 2, hBn 3, hBn 4]
  · simp only [iteratedDeriv_eq_zero_of_not_mem_tsupport hx, mul_zero, add_zero, norm_zero]
    have := hBn 1; have := hBn 2; have := hBn 3; have := hBn 4
    positivity

theorem u_sup_bound {u : ℝ → ℂ} {ε0 B0 : ℝ}
    (hd : ∀ c : ℝ, 0 < c → ‖iteratedDeriv 0 u c‖ ≤ B0 * (c ^ (-((0 : ℕ) : ℝ))) ^ (1 - ε0))
    (x : ℝ) (hx : 0 < x) : ‖u x‖ ≤ B0 := by
  have := hd x hx
  simpa using this

end Thm102S

end Goldbach1745928.V7.Spectral
