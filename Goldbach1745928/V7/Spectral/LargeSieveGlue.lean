import Goldbach1745928.V7.Spectral.LargeSieveConjBilin

/-!
# Separated weights: integral form of the bilinear Kloosterman large sieve (owner: spec1)

If the weight is an integral of separated pieces,
`F(m,n,γ) = ∫ M(τ) u_τ(m) v_τ(n) w_τ(γ) dτ` with `|u|, |v|, |w| ≤ 1`, then
`|∑_{γ∈C} ∑_{m,n} α_m β_n S_{σσ}(m,n;γ) F(m,n,γ)| ≤ (∫|M|) Λ(N,q/G²) ‖α‖ ‖β‖`.
This is how every separated piece of the Kloosterman side (Mellin / power series in
`√(mn)/γ`) is estimated.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve MeasureTheory

namespace Goldbach1745928.V7.Spectral

/-- `‖(α_n u_n)‖₂ ≤ ‖α‖₂` for `|u_n| ≤ 1`. -/
lemma l2_mul_le (s : Finset ℤ) (α u : ℤ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) :
    Real.sqrt (∑ n ∈ s, ‖α n * u n‖ ^ 2) ≤ Real.sqrt (∑ n ∈ s, ‖α n‖ ^ 2) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  have := hu n
  have h0 := norm_nonneg (u n)
  have h1 := norm_nonneg (α n)
  gcongr
  nlinarith

theorem bilinKl_integral {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ}
    (hC : ∀ γ ∈ C, γ ≤ G) (M : ℤ) (N : ℕ) (α β : ℤ → ℂ) (Mf : ℝ → ℂ) (hMf : Integrable Mf)
    (u v : ℝ → ℤ → ℂ) (w : ℝ → ℝ → ℂ) (hu : ∀ τ m, ‖u τ m‖ ≤ 1) (hv : ∀ τ n, ‖v τ n‖ ≤ 1)
    (hw : ∀ τ γ, ‖w τ γ‖ ≤ 1)
    (hint : ∀ m n γ, Integrable (fun τ => Mf τ * u τ m * v τ n * w τ γ)) :
    ‖∑ γ ∈ C, ∑ m ∈ Finset.Icc (M + 1) (M + N), ∑ n ∈ Finset.Icc (M + 1) (M + N),
        α m * β n * kloostermanSum q σ σ m n γ *
          ∫ τ, Mf τ * u τ m * v τ n * w τ γ‖ ≤
      (∫ τ, ‖Mf τ‖) * largeSieveBound N ((q : ℝ) / G ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖α n‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖β n‖ ^ 2) := by
  set I := Finset.Icc (M + 1) (M + N)
  set Λ := largeSieveBound N ((q : ℝ) / G ^ 2)
  set c := Λ * Real.sqrt (∑ n ∈ I, ‖α n‖ ^ 2) * Real.sqrt (∑ n ∈ I, ‖β n‖ ^ 2)
  have hc : 0 ≤ c := by
    have := largeSieveBound_nonneg' N q G
    positivity
  -- pull the integral out of the finite sums
  have hswap : ∑ γ ∈ C, ∑ m ∈ I, ∑ n ∈ I,
        α m * β n * kloostermanSum q σ σ m n γ * ∫ τ, Mf τ * u τ m * v τ n * w τ γ =
      ∫ τ, ∑ γ ∈ C, ∑ m ∈ I, ∑ n ∈ I,
        α m * β n * kloostermanSum q σ σ m n γ * (Mf τ * u τ m * v τ n * w τ γ) := by
    rw [integral_finsetSum _ (fun γ _ => integrable_finsetSum _ fun m _ =>
      integrable_finsetSum _ fun n _ => (hint m n γ).const_mul _)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [integral_finsetSum _ (fun m _ =>
      integrable_finsetSum _ fun n _ => (hint m n γ).const_mul _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ (fun n _ => (hint m n γ).const_mul _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul]
  rw [hswap]
  have hpt : ∀ τ, ‖∑ γ ∈ C, ∑ m ∈ I, ∑ n ∈ I,
        α m * β n * kloostermanSum q σ σ m n γ * (Mf τ * u τ m * v τ n * w τ γ)‖ ≤
      ‖Mf τ‖ * c := by
    intro τ
    have e : ∑ γ ∈ C, ∑ m ∈ I, ∑ n ∈ I,
        α m * β n * kloostermanSum q σ σ m n γ * (Mf τ * u τ m * v τ n * w τ γ) =
        Mf τ * ∑ γ ∈ C, w τ γ * ∑ m ∈ I, ∑ n ∈ I,
          (α m * u τ m) * (β n * v τ n) * kloostermanSum q σ σ m n γ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (bilinKl_conj hq hσ hll hdi C hC M N (fun m => α m * u τ m)
      (fun n => β n * v τ n) (w τ) 1 (hw τ)).trans ?_
    rw [one_mul]
    have hΛ := largeSieveBound_nonneg' N q G
    simp only [c, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (l2_mul_le I α (u τ) (hu τ))
      (l2_mul_le I β (v τ) (hv τ)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hΛ
  refine (norm_integral_le_of_norm_le (hMf.norm.mul_const c)
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_mul_const]
  simp only [c, mul_assoc, le_refl]

end Goldbach1745928.V7.Spectral
