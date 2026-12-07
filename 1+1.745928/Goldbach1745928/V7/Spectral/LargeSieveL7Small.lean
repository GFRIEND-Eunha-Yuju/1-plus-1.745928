import Goldbach1745928.V7.Spectral.LargeSieveL7Stat
import Goldbach1745928.V7.Spectral.LargeSieveL7Q

/-!
# L7j: per-modulus bound for small moduli `c ≤ N^{1-ε}`

`‖∑_{m,n∼N} ā_m a_n S_{σσ}(m,n;c) h_K⁺(4π√mn/c)‖ ≤ C · N · √τ(c) · ‖a‖²`.
-/

open Real Finset

namespace Goldbach1745928.V7.Spectral.L7

open L6 P3

lemma card_dyZ_le {N : ℝ} (hN : 1 ≤ N) : ((dyZ N).card : ℝ) ≤ 2 * N := by
  have h0 : ((dyZ N).card : ℝ) ≤ (dyadic N).card := by
    exact_mod_cast Finset.card_image_le
  have h1 : ((dyadic N).card : ℝ) ≤ N + 1 := by
    unfold dyadic
    rw [Nat.card_Ioc]
    have h1 := Nat.floor_le (by linarith : (0:ℝ) ≤ 2 * N)
    have h2 : N < ⌊N⌋₊ + 1 := Nat.lt_floor_add_one N
    have hle : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_le_floor (by linarith)
    push_cast [Nat.cast_sub hle]
    linarith
  linarith

/-- **L7j**: small moduli. -/
theorem small_modulus_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C N0 : ℝ, 0 < C ∧ ∀ {D : SpectralFamily}, KuznetsovHyp D →
    ∀ {q : ℕ} {σ : SL2R} {μ : ℝ}, LichtmanCusp q σ μ → ∀ {N : ℝ}, N0 ≤ N →
    ∀ {c : ℕ}, 0 < c → (c : ℝ) ≤ N ^ (1 - ε) → q ∣ c → ∀ {K : ℝ}, 1 ≤ K → ∀ a : ℕ → ℂ,
    ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, (starRingEnd ℂ) (a m) * a n *
        (kloostermanSum q σ σ m n c *
          plusTransform (ksKernel K) (4 * π * Real.sqrt |(m : ℝ) * n| / c))‖ ≤
      C * N * Real.sqrt (c.divisors.card) * l2sq N a := by
  set A : ℕ := ⌈3 / ε⌉₊
  have hεA : 3 ≤ ε * (A + 1) := by
    have h : 3 / ε ≤ A := Nat.le_ceil _
    have : 3 ≤ ε * A := by rw [div_le_iff₀ hε] at h; linarith
    nlinarith
  obtain ⟨Kp, hKp, hB⟩ := modulus_bound A
  refine ⟨4 / π ^ 2 * C7 * Real.sqrt (Cq Kp A) + 1, max (20 * ((A : ℝ) + 2)) 80,
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by positivity) C7_nonneg)
      (Real.sqrt_nonneg _)) one_pos, ?_⟩
  intro D hKz q σ μ hcusp N hN c hc hcN hdvd K hK a
  have hNA : 20 * ((A : ℝ) + 2) ≤ N := le_of_max_le_left hN
  have hN80 : 80 ≤ N := le_of_max_le_right hN
  have hN0 : 0 < N := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hcN' : (c : ℝ) ≤ N := hcN.trans (by
    calc N ^ (1 - ε) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = N := Real.rpow_one N)
  have h := hB hKz hcusp hNA hN80 hc hcN' hdvd hK a
  have hQ := p3Q_le (L := (dyZ N).card) hKp hN0 hc
    (p3_small_cond (by linarith) hε1 hεA hcN (card_dyZ_le (by linarith)))
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg (fun _ _ => by positivity)
  have hτ : 0 ≤ (c.divisors.card : ℝ) := Nat.cast_nonneg _
  have hCq : 0 ≤ Cq Kp A := by unfold Cq; positivity
  have hs : Real.sqrt (N / c) * Real.sqrt (p3Q Kp N A c (dyZ N).card) ≤
      Real.sqrt (Cq Kp A) * (N * Real.sqrt (c.divisors.card)) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc Real.sqrt (N / c * p3Q Kp N A c (dyZ N).card)
        ≤ Real.sqrt (N / c * (Cq Kp A * c * N * c.divisors.card)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ (by positivity))
      _ = Real.sqrt (Cq Kp A * (N ^ 2 * c.divisors.card)) := by
          congr 1; field_simp
      _ = _ := by
          rw [Real.sqrt_mul hCq, Real.sqrt_mul (by positivity), Real.sqrt_sq hN0.le]
  refine h.trans ?_
  have hC7 := C7_nonneg
  have hpi : 0 ≤ 4 / π ^ 2 := by positivity
  calc 4 / π ^ 2 * (C7 * Real.sqrt (N / c) *
        (l2sq N a * Real.sqrt (p3Q Kp N A c (dyZ N).card)))
      = 4 / π ^ 2 * C7 * l2sq N a *
          (Real.sqrt (N / c) * Real.sqrt (p3Q Kp N A c (dyZ N).card)) := by ring
    _ ≤ 4 / π ^ 2 * C7 * l2sq N a * (Real.sqrt (Cq Kp A) * (N * Real.sqrt (c.divisors.card))) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (4 / π ^ 2 * C7 * Real.sqrt (Cq Kp A) + 1) * N * Real.sqrt (c.divisors.card) *
          l2sq N a := by
        have : 0 ≤ N * Real.sqrt (c.divisors.card) * l2sq N a := by positivity
        nlinarith

end Goldbach1745928.V7.Spectral.L7
