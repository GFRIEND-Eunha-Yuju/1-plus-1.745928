import Goldbach1745928.V7.Spectral.LargeSieveHoloExpBlock
import Goldbach1745928.V7.Spectral.LargeSieveHoloAbel

/-!
# Holomorphic strong large sieve, K2a: one block of `x · e^{isθx}` (owner: yuju)

`expBlockX`: the block bound of `expBlock1` with the extra amplitude `x = 4π√(mn)/γ`, via
`x = (4π/G)(G/γ)√m√n` and Abel summation in `γ` (`abel_finset`).
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

theorem expBlockX {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (N θ s : ℝ) (hN : 1 / 2 ≤ N) (hθ : 0 ≤ θ) (hs : |s| ≤ 1)
    (a : ℕ → ℂ) :
    ‖∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
          (((4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) : ℝ) : ℂ) * expW s θ m n γ)‖ ≤
      8 * Real.pi / G * expMaj q N θ G *
        l2sq N (fun n => a n * ((Real.sqrt n : ℝ) : ℂ)) := by
  set a' : ℕ → ℂ := fun n => a n * ((Real.sqrt n : ℝ) : ℂ) with ha'
  set f : ℝ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a' m) * a' n *
      ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * expW s θ m n γ) with hf
  have hpi := Real.pi_pos
  have hE : ∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
          (((4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) : ℝ) : ℂ) * expW s θ m n γ) =
      ((4 * Real.pi / G : ℝ) : ℂ) * ∑ γ ∈ C, ((G / γ : ℝ) : ℂ) * f γ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have hγ0 : 0 < γ := by linarith [(hC γ hγ).1]
    simp only [hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    have hmn : Real.sqrt (|(m : ℝ) * n|) = Real.sqrt m * Real.sqrt n := by
      rw [abs_of_nonneg (by positivity), Real.sqrt_mul (Nat.cast_nonneg _)]
    simp only [ha', map_mul, Complex.conj_ofReal, hmn]
    have hG' : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
    push_cast
    field_simp
  rw [hE, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hl : 0 ≤ l2sq N a' := Finset.sum_nonneg fun n _ => by positivity
  have hM0 : 0 ≤ expMaj q N θ G * l2sq N a' := by
    have : 0 ≤ lsLam q G := by unfold lsLam; positivity
    unfold expMaj; have : 0 ≤ N := by linarith
    positivity
  have hab := abel_finset f (expMaj q N θ G * l2sq N a') C
    (fun C' hC' => expBlock1 hq hσ hll hdi C' hG (fun γ hγ => hC γ (hC'.1 hγ)) N θ s hN hθ hs a')
    (fun γ => G / γ) 2 (by norm_num)
    (fun γ hγ => div_nonneg hG.le (by linarith [(hC γ hγ).1]))
    (fun γ hγ => by
      have h1 := (hC γ hγ).1
      rw [div_le_iff₀ (by linarith)]; linarith)
    (fun γ hγ γ' hγ' hle => by
      have h1 := (hC γ hγ).1
      exact div_le_div_of_nonneg_left hG.le (by linarith) hle)
  calc 4 * Real.pi / G * ‖∑ γ ∈ C, ((G / γ : ℝ) : ℂ) * f γ‖
      ≤ 4 * Real.pi / G * (2 * (expMaj q N θ G * l2sq N a')) := by gcongr
    _ = _ := by ring

end Goldbach1745928.V7.Spectral
