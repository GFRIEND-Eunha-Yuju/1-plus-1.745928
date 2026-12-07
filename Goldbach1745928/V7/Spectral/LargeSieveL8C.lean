import Goldbach1745928.V7.Spectral.LargeSieveL8B

/-!
# L8c: medium γ-blocks for `cos θx − cos x`, gaining `θ − 1`

`∂_θ cosW θ = −x sin(θx)`, `x sin(sx) = x (e^{isx} − e^{−isx})/(2i)`, so by the mean value
theorem the block is `≤ (θ−1) sup_{s∈[1,θ]} |block(x sin(sx))|`, bounded by `blockXE`.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve Complex

namespace Goldbach1745928.V7.Spectral

lemma hasDerivAt_cosW (m n : ℤ) (γ s : ℝ) :
    HasDerivAt (fun θ => cosW θ m n γ) (-xsinW s m n γ) s := by
  unfold cosW xsinW
  have h : HasDerivAt (fun θ : ℝ => Real.cos (xArg m n γ * θ) - 1)
      (-(xArg m n γ * Real.sin (xArg m n γ * s))) s := by
    have := (((hasDerivAt_id' s).const_mul (xArg m n γ)).cos).sub_const 1
    refine this.congr_deriv ?_
    ring
  have := h.ofReal_comp
  convert this using 1
  · funext θ; simp [xArg, mul_comm]
  · push_cast; ring

lemma xsinW_eq (s : ℝ) (m n : ℤ) (γ : ℝ) :
    xsinW s m n γ = ((xArg m n γ : ℝ) : ℂ) * expW 1 s m n γ / (2 * I) -
      ((xArg m n γ : ℝ) : ℂ) * expW (-1) s m n γ / (2 * I) := by
  unfold xsinW expW
  have hx : (4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ) = xArg m n γ := rfl
  rw [hx]
  push_cast
  rw [Complex.sin]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring_nf

/-- The medium-block majorant (for `θ` the largest `s`). -/
def medMaj (q : ℕ) (G N θ : ℝ) (P ℓ : ℕ) : ℝ :=
  8 * Real.pi / G * (Real.exp (2 * (16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N))) *
    (2 / G) * largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P * (2 * N))

section blk
variable {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (M : ℤ) (L : ℕ) (N : ℝ) (hN : 0 < N)
    (hI1 : N ≤ (M : ℝ) + 1) (hI2 : (M : ℝ) + L ≤ 2 * N)
    (P ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hPℓ : L ≤ P * ℓ) (α β : ℤ → ℂ)
include hq hσ hll hdi hG hC hN hI1 hI2 hℓ hPℓ

/-- Block of `x sin(sx)`. -/
theorem blockXS {s θ : ℝ} (hs : 0 ≤ s) (hsθ : s ≤ θ) :
    ‖∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * xsinW s m n γ‖ ≤
      medMaj q G N θ P ℓ * l2I M L α * l2I M L β := by
  have e : ∀ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * xsinW s m n γ =
      (1 / (2 * I)) * ((((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * ((xArg m n γ : ℝ) : ℂ) * expW 1 s m n γ) -
      (1 / (2 * I)) * ((((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * ((xArg m n γ : ℝ) : ℂ) *
            expW (-1) s m n γ) := by
    intro γ _
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [xsinW_eq]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := blockXE hq hσ hll hdi C hG hC M L N s 1 hN hs (by simp) hI1 hI2 P ℓ hℓ hPℓ α β
  have h2 := blockXE hq hσ hll hdi C hG hC M L N s (-1) hN hs (by simp) hI1 hI2 P ℓ hℓ hPℓ α β
  have hmono : 8 * Real.pi / G * (Real.exp (2 * (16 * Real.pi * s * N / G * (((ℓ : ℝ) - 1) / N))) *
        (2 / G) * largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P * (2 * N) * l2I M L α * l2I M L β) ≤
      medMaj q G N θ P ℓ * l2I M L α * l2I M L β := by
    unfold medMaj
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hΛ := largeSieveBound_nonneg ℓ (by positivity : (0 : ℝ) < (q : ℝ) / G ^ 2)
    have := l2I_nonneg M L α
    have := l2I_nonneg M L β
    have hl : (0 : ℝ) ≤ ((ℓ : ℝ) - 1) / N := by
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      exact div_nonneg (by linarith) hN.le
    have : Real.exp (2 * (16 * Real.pi * s * N / G * (((ℓ : ℝ) - 1) / N))) ≤
        Real.exp (2 * (16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N))) := by
      apply Real.exp_le_exp.mpr
      have : 16 * Real.pi * s * N / G ≤ 16 * Real.pi * θ * N / G := by
        gcongr
      nlinarith
    have : 0 ≤ 8 * Real.pi / G := by positivity
    calc _ = 8 * Real.pi / G * (Real.exp (2 * (16 * Real.pi * s * N / G * (((ℓ : ℝ) - 1) / N))) *
        ((2 / G) * largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P * (2 * N) * l2I M L α * l2I M L β)) := by
          ring
      _ ≤ 8 * Real.pi / G * (Real.exp (2 * (16 * Real.pi * θ * N / G * (((ℓ : ℝ) - 1) / N))) *
        ((2 / G) * largeSieveBound ℓ ((q : ℝ) / G ^ 2) * P * (2 * N) * l2I M L α * l2I M L β)) := by
          gcongr
      _ = _ := by ring
  have hI2 : ‖(1 : ℂ) / (2 * I)‖ = 1 / 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I]; norm_num
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hI2]
  linarith

/-- **Medium block for the difference kernel**, gaining `θ − 1`. -/
theorem blockMD {θ : ℝ} (hθ : 1 ≤ θ) :
    ‖∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M + 1) (M + L), ∑ n ∈ Finset.Icc (M + 1) (M + L),
          α m * β n * kloostermanSum q σ σ m n γ * (cosW θ m n γ - cosW 1 m n γ)‖ ≤
      (θ - 1) * (medMaj q G N θ P ℓ * l2I M L α * l2I M L β) := by
  set I₀ := Finset.Icc (M + 1) (M + L)
  set F : ℝ → ℂ := fun t => ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
    ∑ m ∈ I₀, ∑ n ∈ I₀, α m * β n * kloostermanSum q σ σ m n γ * cosW t m n γ
  set F' : ℝ → ℂ := fun t => -∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
    ∑ m ∈ I₀, ∑ n ∈ I₀, α m * β n * kloostermanSum q σ σ m n γ * xsinW t m n γ
  have hF : ∀ t, HasDerivAt F (F' t) t := by
    intro t
    have : HasDerivAt F (∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ I₀, ∑ n ∈ I₀, α m * β n * kloostermanSum q σ σ m n γ * (-xsinW t m n γ)) t := by
      refine HasDerivAt.fun_sum fun γ _ => HasDerivAt.const_mul _ ?_
      refine HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun n _ => ?_
      exact (hasDerivAt_cosW m n γ t).const_mul _
    refine this.congr_deriv ?_
    simp only [F', mul_neg, Finset.sum_neg_distrib]
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (f' := F')
    (C := medMaj q G N θ P ℓ * l2I M L α * l2I M L β)
    (fun t _ => (hF t).hasDerivWithinAt)
    (fun t ht => by
      simp only [F', norm_neg]
      exact blockXS hq hσ hll hdi C hG hC M L N hN hI1 hI2 P ℓ hℓ hPℓ α β
        (by linarith [ht.1]) ht.2.le) θ ⟨hθ, le_rfl⟩
  have e : F θ - F 1 = ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) *
        ∑ m ∈ I₀, ∑ n ∈ I₀,
          α m * β n * kloostermanSum q σ σ m n γ * (cosW θ m n γ - cosW 1 m n γ) := by
    simp only [F, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [← e]
  linarith

end blk

end Goldbach1745928.V7.Spectral
