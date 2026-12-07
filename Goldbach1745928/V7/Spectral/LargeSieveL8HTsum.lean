import Goldbach1745928.V7.Spectral.LargeSieveL8HMain

/-!
# L8i: the `tsum` form of the large-modulus bound (owner: spec3)
-/

open Real Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral.L8

theorem large_modulus_bound_tsum_proved {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C N0 : ℝ, 0 < C ∧ ∀ {D : SpectralFamily}, KuznetsovHyp D →
    ∀ {q : ℕ} {σ : SL2R} {μ : ℝ}, LichtmanCusp q σ μ → ∀ {N : ℝ}, N0 ≤ N →
    ∀ {K : ℝ}, 1 ≤ K → ∀ a : ℕ → ℂ,
    (∀ m ∈ dyadic N, ∀ n ∈ dyadic N,
      Summable (fun γ : modulusSet q σ σ => klTerm q σ K m n γ)) →
    ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ∑' γ : modulusSet q σ σ, (if N ^ (1 - ε) < (γ : ℝ) then klTerm q σ K m n γ else 0)‖ ≤
      C * μ * N ^ (1 + 2 * ε) * l2sq N a := by
  obtain ⟨C, N0, hC, H⟩ := large_modulus_bound_proved hε hε1
  refine ⟨C, N0, hC, fun hKz q σ μ hc N hN K hK a hs => ?_⟩
  classical
  set P : modulusSet q σ σ → Prop := fun γ => N ^ (1 - ε) < (γ : ℝ)
  set f : ℕ → ℕ → modulusSet q σ σ → ℂ := fun m n γ =>
    if P γ then klTerm q σ K m n γ else 0
  have hfs : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, Summable (f m n) := fun m hm n hn => by
    have h := hs m hm n hn
    have hn' : Summable (fun γ : modulusSet q σ σ => ‖klTerm q σ K m n γ‖) :=
      summable_norm_iff.mpr h
    refine Summable.of_norm_bounded hn' fun γ => ?_
    simp only [f]
    split_ifs <;> simp
  set g : modulusSet q σ σ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
    conj (a m) * a n * f m n γ
  have hswap : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * ∑' γ, f m n γ =
      ∑' γ, g γ := by
    simp only [g]
    symm
    rw [Summable.tsum_finsetSum fun m hm => summable_sum fun n hn => (hfs m hm n hn).mul_left _]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Summable.tsum_finsetSum fun n hn => (hfs m hm n hn).mul_left _]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [tsum_mul_left]
  have hgs : Summable g :=
    summable_sum fun m hm => summable_sum fun n hn => (hfs m hm n hn).mul_left _
  have hfin : ∀ F : Finset (modulusSet q σ σ), ‖∑ γ ∈ F, g γ‖ ≤
      C * μ * N ^ (1 + 2 * ε) * l2sq N a := by
    intro F
    have e : ∑ γ ∈ F, g γ = ∑ γ ∈ F.filter P, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
        conj (a m) * a n * klTerm q σ K m n γ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [g, f]
      split_ifs with h
      · rfl
      · simp
    rw [e]
    exact H hKz hc hN hK a _ fun γ hγ => (Finset.mem_filter.mp hγ).2
  show ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * ∑' γ, f m n γ‖ ≤ _
  rw [hswap]
  exact le_of_tendsto' hgs.hasSum.norm hfin

end Goldbach1745928.V7.Spectral.L8
