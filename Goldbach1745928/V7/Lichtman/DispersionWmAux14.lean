import Goldbach1745928.V7.Lichtman.DispersionWmAux13
import Goldbach1745928.V7.Lichtman.DispersionWbAux8

/-!
# `LeafWmain` helpers XIV: sizes, `ω ≤ 12 log x`, `Σ τ(n)/n ≤ 9 (log x)²`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wm_sizes {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε0 : 0 < ε) (hε : ε < 1)
    (hs : CoreScales ε c₀ x N M Q E F S R a) :
    N ≤ c₀ * x ∧ Q ≤ c₀ * x ∧ E ≤ 2 * x ∧ F ≤ 2 * x ∧ S ≤ 4 * x ∧ R ≤ 3 * x := by
  have hN := hs.hN; have hM := hs.hM; have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF
  have hS := hs.hS; have hR := hs.hR
  have hx0 : 0 < x := by linarith
  have hNx : N ≤ c₀ * x := by have := hs.hx₂; nlinarith
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx hε0.le
  have hQN : Q ≤ N := by
    have := hs.hQN
    have : N / x ^ ε ≤ N := div_le_self (by linarith) hxe
    linarith
  have hEF : E * F ≤ x := (hs.hEF).trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show ε / 1000 ≤ 1 by linarith))
  have h51 : N ^ 2 * R ^ 2 * S ≤ x := (hs.h51a).le.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show 1 - 15 * ε / 2 ≤ 1 by linarith))
  have hRS : R ^ 2 * S ≤ x := by
    have hN2 : 1 ≤ N ^ 2 := by nlinarith
    have : R ^ 2 * S ≤ N ^ 2 * (R ^ 2 * S) := le_mul_of_one_le_left (by positivity) hN2
    rw [← mul_assoc] at this; linarith
  have hR2 : 1 / 4 ≤ R ^ 2 := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  have k1 := mul_le_mul_of_nonneg_right hR2 hS0
  have k2 := mul_le_mul_of_nonneg_left hS (sq_nonneg R)
  refine ⟨hNx, hQN.trans hNx, by nlinarith, by nlinarith, by nlinarith, by nlinarith [sq_nonneg (R - 1 / 2)]⟩

theorem wm_omega_le {x : ℝ} (_hx : 1 ≤ x) {Y : ℕ} (hY : 1 ≤ Y) (hYx : (Y : ℝ) ≤ x ^ 6) :
    (Y.primeFactors.card : ℝ) ≤ 12 * Real.log x := by
  refine (wb_card_primeFactors_le hY).trans ?_
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have := Real.log_le_log hY' hYx
  rw [Real.log_pow] at this
  push_cast at this
  linarith

theorem wm_Lam_le {x X : ℝ} (_hx0 : 0 < x) (hx : 1 ≤ Real.log x) (hX : 1 / 2 ≤ X) (hX2 : 2 * X ≤ x ^ 2) :
    ∑ n ∈ dyadic X, (n.divisors.card : ℝ) / n ≤ 9 * Real.log x ^ 2 := by
  refine (wm_sum_tau_div_le hX).trans ?_
  have h1 : Real.log (2 * X) ≤ 2 * Real.log x := by
    have := Real.log_le_log (by linarith) hX2
    rw [Real.log_pow] at this; push_cast at this; linarith
  have h0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  nlinarith

theorem wm_mem_le {X : ℝ} (hX : 1 / 2 ≤ X) {n : ℕ} (hn : n ∈ dyadic X) :
    1 ≤ n ∧ (n : ℝ) ≤ 2 * X :=
  ⟨wb_pos_of_mem_dyadic hn, ((mem_dyadic (by linarith)).mp hn).2⟩

theorem wm_W_all {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε0 : 0 < ε) (hε : ε < 1)
    (hs : CoreScales ε c₀ x N M Q E F S R a) (hc0 : 1 ≤ c₀) (hxc : 384 * c₀ ≤ x) :
    (∀ n ∈ dyadic N, (n.primeFactors.card : ℝ) ≤ 12 * Real.log x) ∧
    (∀ s ∈ dyadic S, ∀ r ∈ dyadic R, ((s * r).primeFactors.card : ℝ) ≤ 12 * Real.log x) ∧
    (∀ q ∈ qSetA a Q, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∀ s ∈ dyadic S, ∀ r ∈ dyadic R,
      ((q * (e * f) * (s * r)).primeFactors.card : ℝ) ≤ 12 * Real.log x) := by
  obtain ⟨hN', hQ', hE', hF', hS', hR'⟩ := wm_sizes hx hε0 hε hs
  have hN := hs.hN; have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF
  have hS := hs.hS; have hR := hs.hR
  have hEF : E * F ≤ x := (hs.hEF).trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show ε / 1000 ≤ 1 by linarith))
  have x2 : x ≤ x ^ 2 := by nlinarith
  have x3 : x ^ 2 ≤ x ^ 3 := by nlinarith
  have x4 : x ^ 3 ≤ x ^ 4 := by nlinarith
  have x5 : x ^ 4 ≤ x ^ 5 := by nlinarith
  have x6 : x ^ 5 ≤ x ^ 6 := by nlinarith
  refine ⟨fun n hn => ?_, fun s hs' r hr => ?_, fun q hq e he f hf s hs' r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := wm_mem_le (by linarith) hn
    exact wm_omega_le hx h1 (by nlinarith)
  · obtain ⟨a1, a2⟩ := wm_mem_le hS hs'
    obtain ⟨b1, b2⟩ := wm_mem_le hR hr
    refine wm_omega_le hx (Nat.one_le_iff_ne_zero.mpr (by positivity)) ?_
    push_cast
    have : (s : ℝ) * r ≤ (2 * S) * (2 * R) := mul_le_mul a2 b2 (by positivity) (by linarith)
    nlinarith
  · obtain ⟨a1, a2⟩ := wm_mem_le hQ (mem_filter.mp hq).1
    obtain ⟨b1, b2⟩ := wm_mem_le hE he
    obtain ⟨c1, c2⟩ := wm_mem_le hF hf
    obtain ⟨d1, d2⟩ := wm_mem_le hS hs'
    obtain ⟨e1, e2⟩ := wm_mem_le hR hr
    refine wm_omega_le hx (Nat.one_le_iff_ne_zero.mpr (by positivity)) ?_
    push_cast
    have t1 : (e : ℝ) * f ≤ 4 * x := by
      have := mul_le_mul b2 c2 (by positivity) (by linarith); nlinarith
    have t2 : (s : ℝ) * r ≤ 48 * x ^ 2 := by
      have := mul_le_mul d2 e2 (by positivity) (by linarith); nlinarith
    have t3 : (q : ℝ) * (e * f) ≤ (2 * (c₀ * x)) * (4 * x) :=
      mul_le_mul (by linarith) t1 (by positivity) (by positivity)
    have t4 : (q : ℝ) * (e * f) * (s * r) ≤ ((2 * (c₀ * x)) * (4 * x)) * (48 * x ^ 2) :=
      mul_le_mul t3 t2 (by positivity) (by positivity)
    have : ((2 * (c₀ * x)) * (4 * x)) * (48 * x ^ 2) = 384 * c₀ * x ^ 4 := by ring
    have : 384 * c₀ * x ^ 4 ≤ x ^ 6 := by
      have : 384 * c₀ * x ^ 4 ≤ x * x ^ 4 := mul_le_mul_of_nonneg_right hxc (by positivity)
      nlinarith
    linarith

end

end Goldbach1745928.V7.Lichtman
