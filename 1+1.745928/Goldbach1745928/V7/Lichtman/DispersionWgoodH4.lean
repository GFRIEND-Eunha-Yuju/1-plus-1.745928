import Goldbach1745928.V7.Lichtman.DispersionWgoodH3

/-! # `LeafWgood`, H4: the error of one tuple, and the scale bound `QEF·SR·N ≤ 2x^{1-8ε}` -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

theorem wgh_mem {T : ℝ} (hT : 1 / 2 ≤ T) {n : ℕ} (hn : n ∈ dyadic T) :
    T < n ∧ (n : ℝ) ≤ 2 * T ∧ 0 < n := by
  have := (mem_dyadic (by linarith)).mp hn
  refine ⟨this.1, this.2, ?_⟩
  have : (0 : ℝ) < n := by linarith [this.1]
  exact_mod_cast this

theorem wgh_one_lt {N : ℝ} (hN : 1 ≤ N) {n : ℕ} (hn : n ∈ dyadic N) : 1 < n := by
  have := (wgh_mem (by linarith) hn).1
  have : (1 : ℝ) < n := by linarith
  exact_mod_cast this

/-- **Error of one tuple**: `|kInner(ΦWG) - wghX| ≤ 4N²T + 8N²/D`. -/
theorem wgh_tuple (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℕ → ℝ), (∀ n, |α n| ≤ 1) → ∀ (a : ℤ) (N Cl x M H : ℝ),
    1 ≤ N → 0 < M → 0 ≤ H → ∀ ℓ ρ₁ ρ₂ : ℕ, 0 < ℓ → 0 < ρ₁ → 0 < ρ₂ → ℓ.Coprime a.natAbs →
    ∀ D T : ℝ, 0 < D → D ≤ ((ℓ * ρ₁ : ℕ) : ℝ) → D ≤ ((ℓ * ρ₂ : ℕ) : ℝ) →
      C / (1 + M / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) * H) ^ k ≤ T →
      |kInner α N M (ΦWG a N Cl x) ℓ ρ₁ ρ₂ - wghX α a N Cl x M H ℓ ρ₁ ρ₂| ≤
        4 * N ^ 2 * T + 8 * N ^ 2 / D := by
  obtain ⟨C, hC, hP⟩ := wgh_point k
  refine ⟨C, hC, fun α hα a N Cl x M H hN hM hH ℓ ρ₁ ρ₂ hℓ hρ₁ hρ₂ hℓa D T hD h1 h2 hT => ?_⟩
  rw [wgh_kInner_eq]
  unfold wghX
  simp only [← sum_sub_distrib]
  have hpt : ∀ n₁ ∈ dyadic N, ∀ n₂ ∈ dyadic N,
      |α n₁ * α n₂ * wghG a N Cl x M ℓ ρ₁ ρ₂ n₁ n₂ -
        (α n₁ * α n₂ * (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then
            M * dyadicCutoffMass / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) else 0) +
          α n₁ * α n₂ * (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then
            wgOsc a M H ℓ ρ₁ ρ₂ n₁ n₂ else 0).re)| ≤ T + wghD ℓ ρ₁ ρ₂ n₁ n₂ := by
    intro n₁ hn₁ n₂ hn₂
    have hp := hP a N Cl x M H hM hH ℓ ρ₁ ρ₂ n₁ n₂ hℓ hρ₁ hρ₂ (wgh_one_lt hN hn₁)
      (wgh_one_lt hN hn₂) hℓa
    rw [← mul_add, ← mul_sub, abs_mul]
    have hαα : |α n₁ * α n₂| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ (hα n₁) (abs_nonneg _) (hα n₂)
    have e : wghG a N Cl x M ℓ ρ₁ ρ₂ n₁ n₂ -
        ((if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then
            M * dyadicCutoffMass / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) else 0) +
          (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then wgOsc a M H ℓ ρ₁ ρ₂ n₁ n₂ else 0).re) =
        wghG a N Cl x M ℓ ρ₁ ρ₂ n₁ n₂ -
          (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then
            M * dyadicCutoffMass / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) else 0) -
          (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then wgOsc a M H ℓ ρ₁ ρ₂ n₁ n₂ else 0).re := by ring
    rw [e]
    calc _ ≤ 1 * (T + wghD ℓ ρ₁ ρ₂ n₁ n₂) :=
          mul_le_mul hαα (hp.trans (by linarith)) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hcard := card_dyadic_le_two (show (1 : ℝ) / 2 ≤ N by linarith)
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  calc _ ≤ ∑ n₁ ∈ dyadic N, |∑ n₂ ∈ dyadic N, _| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, (T + wghD ℓ ρ₁ ρ₂ n₁ n₂) :=
        sum_le_sum fun n₁ hn₁ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun n₂ hn₂ => hpt n₁ hn₁ n₂ hn₂)
    _ = (dyadic N).card * ((dyadic N).card * T) +
          ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wghD ℓ ρ₁ ρ₂ n₁ n₂ := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ (2 * N) * ((2 * N) * T) + 8 * N ^ 2 / D := by
        gcongr
        · exact wgh_sum_D_le hN hD h1 h2
    _ = _ := by ring

/-- `Q E F (S R) N ≤ 2 x^{1-8ε}` from `CoreScales`. -/
theorem wgh_P_le {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hs : CoreScales ε c₀ x N M Q E F S R a)
    (hε : 0 < ε) (hx : 1 ≤ x) : Q * E * F * (S * R) * N ≤ 2 * x ^ (1 - 8 * ε) := by
  have hx0 : 0 < x := by linarith
  have hxε : 0 < x ^ ε := rpow_pos_of_pos hx0 _
  have hE0 : 0 ≤ E := by linarith [hs.hE]
  have hF0 : 0 ≤ F := by linarith [hs.hF]
  have hS0 : 0 ≤ S := by linarith [hs.hS]
  have hR0 : 0 ≤ R := by linarith [hs.hR]
  have hN0 : 0 ≤ N := by linarith [hs.hN]
  have hQN : Q * x ^ ε ≤ N := by
    have := hs.hQN; rw [lt_div_iff₀ hxε] at this; exact this.le
  have hSR : S * R ≤ 2 * (S * R ^ 2) := by
    have := mul_nonneg (mul_nonneg hS0 hR0) (show 0 ≤ 2 * R - 1 by linarith [hs.hR])
    nlinarith
  have h1 : E * F * (S * R) ≤ x ^ (ε / 1000) * (2 * (S * R ^ 2)) :=
    mul_le_mul hs.hEF hSR (by positivity) (by positivity)
  have h2 : Q * N * x ^ ε ≤ N * N := by nlinarith
  have hN2 : N ^ 2 * R ^ 2 * S ≤ x ^ (1 - 15 * ε / 2) := hs.h51a.le
  have key : Q * E * F * (S * R) * N * x ^ ε ≤ 2 * x ^ (1 - 15 * ε / 2) * x ^ (ε / 1000) := by
    calc Q * E * F * (S * R) * N * x ^ ε = (Q * N * x ^ ε) * (E * F * (S * R)) := by ring
      _ ≤ (N * N) * (x ^ (ε / 1000) * (2 * (S * R ^ 2))) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 2 * (N ^ 2 * R ^ 2 * S) * x ^ (ε / 1000) := by ring
      _ ≤ 2 * x ^ (1 - 15 * ε / 2) * x ^ (ε / 1000) := by gcongr
  have e : 2 * x ^ (1 - 15 * ε / 2) * x ^ (ε / 1000) =
      2 * x ^ (1 - 15 * ε / 2 + ε / 1000 - ε) * x ^ ε := by
    rw [mul_assoc, mul_assoc, ← rpow_add hx0, ← rpow_add hx0]; ring_nf
  rw [e] at key
  have key' := le_of_mul_le_mul_right key hxε
  refine key'.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx ?_) (by norm_num))
  linarith

end

end Goldbach1745928.V7.Lichtman
