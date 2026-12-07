import Goldbach1745928.V7.Spectral.Thm102Eis
import Goldbach1745928.V7.Spectral.Thm102Exc

/-!
# Spectral layer, Theorem 10.2: the Maass and Eisenstein parts of a block (owner: yuju)

* `maass_part`: `‖∑'_j z_j‖` for `z_j = g(κ_j)/cosh(πκ_j) · conj(L_j) · Left_j`, regular part by
  `reg_block`, exceptional part by `exc_block`.
* `norm_sum_integral_le`: `‖∑_c ∫ f_c‖ ≤ B` from a lower-integral bound for `∑_c ‖f_c‖`.
-/

noncomputable section

open Finset ComplexConjugate Complex MeasureTheory
open scoped Classical ENNReal

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- `‖∑_c ∫ f_c‖ ≤ B` from `∫⁻ ofReal (G) ≤ ofReal B`, `∑_c ‖f_c t‖ ≤ G t`. -/
theorem norm_sum_integral_le {Cu : Type*} [Fintype Cu] (f : Cu → ℝ → ℂ) (G : ℝ → ℝ)
    (hG : ∀ t, ∑ c, ‖f c t‖ ≤ G t) {B : ℝ}
    (hB : ∫⁻ t, ENNReal.ofReal (G t) ≤ ENNReal.ofReal B) (hB0 : 0 ≤ B) :
    ‖∑ c, ∫ t, f c t‖ ≤ B := by
  have h1 : ENNReal.ofReal (∑ c, ‖∫ t, f c t‖) ≤ ENNReal.ofReal B := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => norm_nonneg _)]
    calc ∑ c, ENNReal.ofReal ‖∫ t, f c t‖
        ≤ ∑ c, ∫⁻ t, ENNReal.ofReal ‖f c t‖ := Finset.sum_le_sum fun c _ => by
          rw [ofReal_norm]
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
          simp_rw [ofReal_norm]
      _ ≤ ∫⁻ t, ∑ c, ENNReal.ofReal ‖f c t‖ := sum_lintegral_le _ _ _
      _ ≤ ∫⁻ t, ENNReal.ofReal (G t) := lintegral_mono fun t => by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hG t)
      _ ≤ _ := hB
  exact (norm_sum_le _ _).trans ((ENNReal.ofReal_le_ofReal_iff hB0).mp h1)

/-- **Maass part of a block**: regular spectrum by `reg_block`, exceptional by `exc_block`,
with an abstract bound `Ex n''` for the exceptional `m`-side. -/
theorem maass_part {q : ℕ} (Dq : SpectralData q) (σ : SL2R) (g : ℂ → ℂ)
    {Cb Z Cε μ e : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hCε : 0 ≤ Cε) (hμ : 0 ≤ μ)
    (h1 : ∀ r : ℝ, ‖g r‖ ≤ Cb * (1 + |Real.log Z|) / (1 + Z))
    (h2 : ∀ r : ℝ, max (2 * Z) 1 ≤ |r| → ‖g r‖ ≤ Cb * (|r| ^ (-(5 / 2 : ℝ)) + Z / |r| ^ 3))
    (hLS : ∀ τ : SL2R, (τ = 1 ∨ τ = σ) → ∀ K : ℝ, 1 ≤ K → ∀ M' : ℝ, 1 / 2 ≤ M' →
      ∀ a : ℕ → ℂ, ∀ F : Finset Dq.MaassIdx,
      ∑ j ∈ F.filter (fun j => ‖Dq.κ j‖ ≤ K),
          ‖maassLin Dq j τ M' a‖ ^ 2 / ‖Complex.cosh (Real.pi * Dq.κ j)‖ ≤
        Cε * (K ^ 2 + μ * M' ^ (1 + e)) * l2sq M' a)
    (hKS : ∀ j, (Dq.κ j).im ≤ 7 / 64)
    (hg : ∀ t : ℝ, 0 < t → t < 1 / 2 →
      ‖g (t * I)‖ ≤ Cb * (1 + Z ^ (-2 * t)) * (1 + |Real.log Z|) / (1 + Z))
    (a' : ℤ) (M N : ℝ) (hM : 1 / 2 ≤ M) (A B : ℕ → ℂ) {CA : ℝ} (hCA : 0 ≤ CA)
    (u : ℕ → ℕ → ℂ) (hu : TwistBounded u)
    (hABL : ∀ x : ℂ, (∀ n'' ∈ smoothDivisors a' (2 * (N / 2)),
        Summable (fun i => ind Dq.κ x i * ‖ablPieceTw a' (N / 2) B (Dq.ρ i σ) (u n'') n''‖ ^ 2)) →
      Summable (fun i => ind Dq.κ x i * ‖ablLeft a' (N / 2) B (Dq.ρ i σ)‖ ^ 2) ∧
      Real.sqrt (∑' i, ind Dq.κ x i * ‖ablLeft a' (N / 2) B (Dq.ρ i σ)‖ ^ 2) ≤
        CA * ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)), (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          Real.sqrt (∑' i, ind Dq.κ x i * ‖ablPieceTw a' (N / 2) B (Dq.ρ i σ) (u n'') n''‖ ^ 2))
    (Y : ℝ) (hY : Z⁻¹ ≤ Y) (X0 : ℕ → ℝ) (hX0 : ∀ n, 1 ≤ X0 n) (W : ℕ → ℝ)
    (h91 : ∀ n'' ∈ smoothDivisors a' (2 * (N / 2)), ∀ G : Finset Dq.MaassIdx,
      ∑ j ∈ G.filter (fun j => Dq.IsExceptional j), X0 n'' ^ (2 * (Dq.κ j).im) *
        ‖maassLin Dq j σ (N / 2 / n'') (pieceCoefTw a' B (u n'') n'')‖ ^ 2 ≤ W n'')
    (Ex : ℕ → ℝ)
    (hEx : ∀ n'' ∈ smoothDivisors a' (2 * (N / 2)), ∀ F : Finset Dq.MaassIdx,
      ∑ j ∈ F.filter (fun j => Dq.IsExceptional j),
        (1 + Y / Real.sqrt (X0 n'')) ^ (4 * (Dq.κ j).im) *
          ‖maassLin Dq j 1 M (fun m => conj (A m))‖ ^ 2 ≤ Ex n'')
    (z : Dq.MaassIdx → ℂ)
    (hz : ∀ j, z j = g (Dq.κ j) / Complex.cosh (Real.pi * Dq.κ j) *
      conj (maassLin Dq j 1 M (fun m => conj (A m))) * ablLeft a' (N / 2) B (Dq.ρ j σ)) :
    ‖∑' j, z j‖ ≤
      CA * ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)), (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
        (Real.sqrt (regBd Cb Z Cε μ e M (l2sq M (fun m => conj (A m)))) *
          Real.sqrt (regBd Cb Z Cε μ e (N / 2 / n'') (l2sq (N / 2 / n'') (pieceCoef a' B n'')))) +
      CA * ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)), (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
        (Real.sqrt (4 * Cb * (1 + |Real.log Z|) / (1 + Z) * Ex n'') *
          Real.sqrt (4 * Cb * (1 + |Real.log Z|) / (1 + Z) * W n'')) := by
  refine norm_tsum_le_of_finite z _ fun F => ?_
  have hn : ∀ j, ‖z j‖ = ‖g (Dq.κ j) / Complex.cosh (Real.pi * Dq.κ j)‖ *
      ‖conj (maassLin Dq j 1 M (fun m => conj (A m)))‖ * ‖ablLeft a' (N / 2) B (Dq.ρ j σ)‖ :=
    fun j => by rw [hz j, norm_mul, norm_mul]
  simp_rw [hn]
  rw [← Finset.sum_filter_not_add_sum_filter F (fun j => Dq.IsExceptional j)]
  refine add_le_add ?_ ?_
  · exact reg_block Dq σ g hCb hZ hCε hμ h1 h2 hLS a' M N hM A B hCA u hu hABL F
  · have hg' : ∀ t : ℝ, 0 < t → t < 1 / 2 →
        ‖g (t * I)‖ ≤ Cb * (1 + |Real.log Z|) * (1 + Z ^ (-2 * t)) / (1 + Z) := fun t h0 h1 =>
      (hg t h0 h1).trans (le_of_eq (by ring))
    have e4 : 4 * Cb * (1 + |Real.log Z|) / (1 + Z) = 4 * (Cb * (1 + |Real.log Z|)) / (1 + Z) := by
      ring
    rw [e4]
    refine (exc_block Dq σ g (by positivity) hZ hKS hg' a' M N A B hCA u hABL Y hY X0 hX0 W h91
      F).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n'' hn'' => ?_) hCA
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _)) (by positivity)
    exact mul_le_mul_of_nonneg_left (hEx n'' hn'' F) (by positivity)

end Thm102S

end Goldbach1745928.V7.Spectral
