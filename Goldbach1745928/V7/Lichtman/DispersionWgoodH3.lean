import Goldbach1745928.V7.Lichtman.DispersionWgoodH2
import Goldbach1745928.V7.Lichtman.DispersionUVAux

/-! # `LeafWgood`, H3: the per-tuple main term `wghX`, its sum, and the per-tuple error -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

/-- Zero frequency plus the frequencies `1 ≤ |h| ≤ H` of one tuple, summed over `n₁, n₂`. -/
def wghX (α : ℕ → ℝ) (a : ℤ) (N Cl x M H : ℝ) (ℓ ρ₁ ρ₂ : ℕ) : ℝ :=
  ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
    (α n₁ * α n₂ * (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then
        M * dyadicCutoffMass / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) else 0) +
      α n₁ * α n₂ * (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then wgOsc a M H ℓ ρ₁ ρ₂ n₁ n₂ else 0).re)

theorem wgh_kInner_eq (α : ℕ → ℝ) (a : ℤ) (N Cl x M : ℝ) (ℓ ρ₁ ρ₂ : ℕ) :
    kInner α N M (ΦWG a N Cl x) ℓ ρ₁ ρ₂ =
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ * wghG a N Cl x M ℓ ρ₁ ρ₂ n₁ n₂ := by
  unfold kInner wghG
  simp only [mul_sum]
  refine Finset.sum_comm.trans ?_
  refine sum_congr rfl fun n₁ _ => ?_
  refine Finset.sum_comm.trans ?_
  refine sum_congr rfl fun n₂ _ => sum_congr rfl fun m _ => ?_
  ring

/-- The tuple sum of `wghX` is `Ymain + Re(M·E₂)`. -/
theorem wgh_sum_X (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R H Cl x : ℝ) :
    ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
          (c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) *
            wghX α a N Cl x M H (q * (e * f)) (s₁ * r₁) (s₂ * r₂) =
      Ymain α c c' a N M Q E F S R Cl x +
        (((M : ℝ) : ℂ) * dispE2 α c c' a N M Q E F S R H Cl x).re := by
  rw [wgh_E2_eq]
  unfold Ymain wghX
  simp only [Complex.re_sum, Complex.re_ofReal_mul, mul_add, sum_add_distrib]

/-- Off-diagonal congruent pairs: `∑_{n₁,n₂ ∼ N} wghD ≤ 8N²/D` when `ℓρᵢ ≥ D`. -/
theorem wgh_sum_D_le {N : ℝ} (hN : 1 ≤ N) {ℓ ρ₁ ρ₂ : ℕ} {D : ℝ} (hD : 0 < D)
    (h1 : D ≤ ((ℓ * ρ₁ : ℕ) : ℝ)) (h2 : D ≤ ((ℓ * ρ₂ : ℕ) : ℝ)) :
    ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wghD ℓ ρ₁ ρ₂ n₁ n₂ ≤ 8 * N ^ 2 / D := by
  have hk1 : 0 < ℓ * ρ₁ := by
    have : (0 : ℝ) < ((ℓ * ρ₁ : ℕ) : ℝ) := hD.trans_le h1
    exact_mod_cast this
  have hk2 : 0 < ℓ * ρ₂ := by
    have : (0 : ℝ) < ((ℓ * ρ₂ : ℕ) : ℝ) := hD.trans_le h2
    exact_mod_cast this
  have hcard := card_dyadic_le_two (show (1 : ℝ) / 2 ≤ N by linarith)
  have key : ∀ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, wghD ℓ ρ₁ ρ₂ n₁ n₂ ≤ 4 * N / D := by
    intro n₁ hn₁
    unfold wghD
    rw [sum_add_distrib]
    have e2 : ∀ n₂ : ℕ, (n₁ ≡ n₂ [MOD ℓ * ρ₁] ∧ n₁ ≠ n₂) ↔ (n₂ ≡ n₁ [MOD ℓ * ρ₁] ∧ n₂ ≠ n₁) :=
      fun n₂ => ⟨fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩,
        fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
    simp only [e2]
    rw [Finset.sum_boole, Finset.sum_boole]
    have c1 := wm_card_dyadic_offdiag_le (by linarith : (0 : ℝ) ≤ N) hk2 hn₁
    have c2 := wm_card_dyadic_offdiag_le (by linarith : (0 : ℝ) ≤ N) hk1 hn₁
    have d1 : 2 * N / ((ℓ * ρ₂ : ℕ) : ℝ) ≤ 2 * N / D :=
      div_le_div_of_nonneg_left (by linarith) hD h2
    have d2 : 2 * N / ((ℓ * ρ₁ : ℕ) : ℝ) ≤ 2 * N / D :=
      div_le_div_of_nonneg_left (by linarith) hD h1
    have : 4 * N / D = 2 * N / D + 2 * N / D := by ring
    push_cast at c1 c2 d1 d2 ⊢
    linarith
  calc _ ≤ ∑ n₁ ∈ dyadic N, 4 * N / D := sum_le_sum key
    _ = (dyadic N).card * (4 * N / D) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * N) * (4 * N / D) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 8 * N ^ 2 / D := by ring

end

end Goldbach1745928.V7.Lichtman
