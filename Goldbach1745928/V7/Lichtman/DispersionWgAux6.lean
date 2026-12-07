import Goldbach1745928.V7.Lichtman.DispersionWgAux5
import Goldbach1745928.V7.Lichtman.DispersionUVAux

/-! # `LeafWgood`, auxiliary 6: `kSum ΦWG - Ymain - Re(M E₂)` as one tuple sum; diagonal count -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

theorem kInner_WG (α : ℕ → ℝ) (a : ℤ) (N Cl x M : ℝ) (ℓ ρ₁ ρ₂ : ℕ) :
    kInner α N M (ΦWG a N Cl x) ℓ ρ₁ ρ₂ =
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ * wgG a N Cl x M ℓ ρ₁ ρ₂ n₁ n₂ := by
  unfold kInner wgG
  simp only [mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n₂ _ => sum_congr rfl fun m _ => ?_
  ring

/-- The error of `W_good` as one tuple sum. -/
theorem wg_split (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R H Cl x : ℝ) :
    kSum α c c' a N M Q E F S R (ΦWG a N Cl x) - Ymain α c c' a N M Q E F S R Cl x -
        (((M : ℝ) : ℂ) * dispE2 α c c' a N M Q E F S R H Cl x).re =
      ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
          (c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) *
            ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
              (wgG a N Cl x M (q * (e * f)) (s₁ * r₁) (s₂ * r₂) n₁ n₂ -
                (if goodK a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) n₁ n₂ then
                  (M * dyadicCutoffMass) / ((q * (e * f) * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ)
                  else 0) -
                (if goodK a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) n₁ n₂ then
                  wgOsc a M H (q * (e * f)) (s₁ * r₁) (s₂ * r₂) n₁ n₂ else 0).re) := by
  rw [kSum_eq_tuples, wg_E2_eq]
  simp only [Complex.re_sum, Complex.re_ofReal_mul]
  unfold Ymain
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  refine sum_congr rfl fun s₁ _ => sum_congr rfl fun r₁ _ => ?_
  refine sum_congr rfl fun s₂ _ => sum_congr rfl fun r₂ _ => ?_
  rw [kInner_WG]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
  ring

/-- `∑_{n₀ ∼ N} #{n ∼ N : n ≡ n₀ (m), n ≠ n₀} ≤ 2N · 2N/m`. -/
theorem wg_offdiag_sum_le {N : ℝ} (hN : 1 / 2 ≤ N) {m : ℕ} (hm : 0 < m) :
    ∑ n₀ ∈ dyadic N, ∑ n ∈ dyadic N, (if n ≡ n₀ [MOD m] ∧ n ≠ n₀ then (1 : ℝ) else 0) ≤
      2 * N * (2 * N / m) := by
  have hc := card_dyadic_le_two hN
  have h1 : ∀ n₀ ∈ dyadic N,
      ∑ n ∈ dyadic N, (if n ≡ n₀ [MOD m] ∧ n ≠ n₀ then (1 : ℝ) else 0) ≤ 2 * N / m := by
    intro n₀ hn₀
    rw [Finset.sum_boole]
    exact wm_card_dyadic_offdiag_le (by linarith) hm hn₀
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- The diagonal majorant summed over `n₁, n₂`. -/
theorem wg_wgD_sum_le {N : ℝ} (hN : 1 / 2 ≤ N) {ℓ ρ₁ ρ₂ : ℕ} (h1 : 0 < ℓ * ρ₁)
    (h2 : 0 < ℓ * ρ₂) {P : ℝ} (hP : 0 < P) (hP1 : P ≤ ((ℓ * ρ₁ : ℕ) : ℝ))
    (hP2 : P ≤ ((ℓ * ρ₂ : ℕ) : ℝ)) :
    ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wgD ℓ ρ₁ ρ₂ n₁ n₂ ≤ 8 * N ^ 2 / P := by
  unfold wgD
  simp only [sum_add_distrib]
  have a1 := wg_offdiag_sum_le hN h2
  have a2 := wg_offdiag_sum_le hN h1
  rw [Finset.sum_comm (f := fun n₁ n₂ =>
    if n₁ ≡ n₂ [MOD ℓ * ρ₁] ∧ n₁ ≠ n₂ then (1 : ℝ) else 0)]
  have b1 : 2 * N * (2 * N / ((ℓ * ρ₂ : ℕ) : ℝ)) ≤ 2 * N * (2 * N / P) := by
    gcongr
  have b2 : 2 * N * (2 * N / ((ℓ * ρ₁ : ℕ) : ℝ)) ≤ 2 * N * (2 * N / P) := by
    gcongr
  have : 2 * N * (2 * N / P) + 2 * N * (2 * N / P) = 8 * N ^ 2 / P := by ring
  linarith

-- PLACEHOLDER_WG6

end

end Goldbach1745928.V7.Lichtman
