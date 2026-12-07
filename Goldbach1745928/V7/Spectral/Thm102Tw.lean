import Goldbach1745928.V7.Spectral.Thm102Reg

/-!
# Spectral layer, Theorem 10.2: twisted ABL pieces (wave 10, owner: spec1)

Helpers for the wave-10 twisted `ABLFactorizationHyp`: the twisted piece coefficient
`pieceCoefTwS a b u n'' n = pieceCoef a b n'' n * u n`, its `l2sq` is at most that of
`pieceCoef` when `‖u‖ ≤ 1`.
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- Twisted coefficients of an ABL piece: `n ↦ 1_{(n,a)=1} b(n n'') u(n)`. -/
def pieceCoefTwS (a : ℤ) (b : ℕ → ℂ) (u : ℕ → ℂ) (n'' : ℕ) (n : ℕ) : ℂ :=
  pieceCoef a b n'' n * u n

lemma ablPieceTw_eq_sumS (a : ℤ) (N : ℝ) (b : ℕ → ℂ) (F : ℤ → ℂ) (u : ℕ → ℂ) (n'' : ℕ) :
    ablPieceTw a N b F u n'' = ∑ n ∈ dyadic (N / n''), pieceCoefTwS a b u n'' n * F n := by
  unfold ablPieceTw dyadicCoprime pieceCoefTwS pieceCoef
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

lemma l2sq_pieceCoefTwS_le (M : ℝ) (a : ℤ) (b : ℕ → ℂ) {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1)
    (n'' : ℕ) : l2sq M (pieceCoefTwS a b u n'') ≤ l2sq M (pieceCoef a b n'') := by
  unfold l2sq pieceCoefTwS
  refine Finset.sum_le_sum fun n _ => ?_
  rw [norm_mul, mul_pow]
  have h0 : ‖u n‖ ^ 2 ≤ 1 := by
    have := hu n; nlinarith [norm_nonneg (u n)]
  nlinarith [sq_nonneg ‖pieceCoef a b n'' n‖]

end Thm102S

end Goldbach1745928.V7.Spectral
