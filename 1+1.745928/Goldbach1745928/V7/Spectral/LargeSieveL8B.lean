import Goldbach1745928.V7.Spectral.LargeSieveSepB2
import Goldbach1745928.V7.Spectral.LargeSieveHoloAbel

/-!
# L8b: medium γ-blocks for the kernel `x e^{±isx}` and `x sin(sx)`

`x = 4π√|mn|/γ` is separable: `x/γ = (4π/γ)·√|m|·√|n|/γ`, the weight `4π/γ` is antitone, so
Abel summation (`abel_finset`) reduces to `cellsBound` with `α √|m|`, `β √|n|`.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve Complex

namespace Goldbach1745928.V7.Spectral

/-- `x = 4π√|mn|/γ`. -/
def xArg (m n : ℤ) (γ : ℝ) : ℝ := 4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ

/-- The kernel `x sin(sx)`. -/
def xsinW (s : ℝ) (m n : ℤ) (γ : ℝ) : ℂ := ((xArg m n γ * Real.sin (xArg m n γ * s) : ℝ) : ℂ)

lemma l2I_sqrt_le (M : ℤ) (L : ℕ) (N : ℝ) (hI : ∀ m ∈ Finset.Icc (M + 1) (M + L),
    |(m : ℝ)| ≤ 2 * N) (α : ℤ → ℂ) :
    l2I M L (fun m => α m * ((Real.sqrt |(m : ℝ)| : ℝ) : ℂ)) ≤
      Real.sqrt (2 * N) * l2I M L α := by
  unfold l2I
  rw [← Real.sqrt_mul' _ (Finset.sum_nonneg fun _ _ => by positivity)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (abs_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hI m hm) (by positivity)

lemma sum_lower_eq {q : ℕ} {σ : SL2R} (C : Finset ℝ) (M : ℤ) (L : ℕ) (s θ : ℝ)
    (α β : ℤ → ℂ) :
    ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * ((xArg m n γ : ℝ) : ℂ) * expW s θ m n γ =
      ∑ γ ∈ C, ((4 * Real.pi / γ : ℝ) : ℂ) * ((((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          (α m * ((Real.sqrt |(m : ℝ)| : ℝ) : ℂ)) * (β n * ((Real.sqrt |(n : ℝ)| : ℝ) : ℂ)) *
            kloostermanSum q σ σ m n γ * expW s θ m n γ) := by
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  unfold xArg
  rw [abs_mul, Real.sqrt_mul (abs_nonneg _)]
  push_cast
  ring

/-- **Medium block** for the kernel `x e^{isθx}`. -/
theorem blockXE {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (M : ℤ) (L : ℕ) (N θ s : ℝ) (hN : 0 < N)
    (hθ : 0 ≤ θ) (hs : |s| ≤ 1) (hI1 : N ≤ (M : ℝ) + 1) (hI2 : (M : ℝ) + L ≤ 2 * N)
    (P ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hPℓ : L ≤ P * ℓ) (α β : ℤ → ℂ) :
    ‖∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * ((xArg m n γ : ℝ) : ℂ) * expW s θ m n γ‖ ≤
      8 * Real.pi / G * (Real.exp (2 * (16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N))) *
        (2 / G) * largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P * (2 * N) * l2I M L α *
          l2I M L β) := by
  rw [sum_lower_eq]
  set α' : ℤ → ℂ := fun m => α m * ((Real.sqrt |(m : ℝ)| : ℝ) : ℂ)
  set β' : ℤ → ℂ := fun n => β n * ((Real.sqrt |(n : ℝ)| : ℝ) : ℂ)
  have hI : ∀ m ∈ Finset.Icc (M + 1) (M + L), |(m : ℝ)| ≤ 2 * N := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have h1 : (M : ℝ) + 1 ≤ m := by exact_mod_cast hm.1
    have h2 : (m : ℝ) ≤ M + L := by exact_mod_cast hm.2
    rw [abs_of_nonneg (by linarith)]; linarith
  have hα := l2I_sqrt_le M L N hI α
  have hβ := l2I_sqrt_le M L N hI β
  set E := Real.exp (2 * (16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N)))
  set Λ := largeSieveBound ℓ ((q : ℝ) / G ^ 2)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hΛ : 0 ≤ Λ := largeSieveBound_nonneg ℓ (by positivity)
  have hcell : ∀ C', IsLowerIn C' C → ‖∑ γ ∈ C', (((1 : ℝ) / γ : ℝ) : ℂ) *
      ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
        α' m * β' n * kloostermanSum q σ σ m n γ * expW s θ m n γ‖ ≤
      E * (2 / G) * Λ * P * (2 * N) * l2I M L α * l2I M L β := by
    intro C' hC'
    refine (cellsBound hq hσ hll hdi C' hG (fun γ hγ => hC γ (hC'.1 hγ)) M L N θ s hN hθ hs
      hI1 hI2 P ℓ hℓ hPℓ α' β').trans ?_
    have h0 : 0 ≤ E * (2 / G) * Λ * P := by positivity
    have hs2 : Real.sqrt (2 * N) * Real.sqrt (2 * N) = 2 * N := Real.mul_self_sqrt (by positivity)
    have := l2I_nonneg M L α
    have := l2I_nonneg M L β
    have := l2I_nonneg M L α'
    have := l2I_nonneg M L β'
    calc E * (2 / G) * Λ * P * l2I M L α' * l2I M L β' ≤
        E * (2 / G) * Λ * P * (Real.sqrt (2 * N) * l2I M L α) *
          (Real.sqrt (2 * N) * l2I M L β) := by gcongr
      _ = E * (2 / G) * Λ * P * (Real.sqrt (2 * N) * Real.sqrt (2 * N)) * l2I M L α *
          l2I M L β := by ring
      _ = _ := by rw [hs2]
  have hb := abel_finset _ _ C hcell (fun γ => 4 * Real.pi / γ) (8 * Real.pi / G)
    (by positivity)
    (fun γ hγ => by have := (hC γ hγ).1; have : 0 < γ := (by linarith); positivity)
    (fun γ hγ => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      rw [div_le_div_iff₀ hγ0 hG]; nlinarith [Real.pi_pos])
    (fun γ hγ γ' hγ' hle => by
      have := (hC γ hγ).1
      have hγ0 : 0 < γ := by linarith
      exact div_le_div_of_nonneg_left (by positivity) hγ0 hle)
  refine hb.trans (le_of_eq ?_)
  ring

end Goldbach1745928.V7.Spectral
