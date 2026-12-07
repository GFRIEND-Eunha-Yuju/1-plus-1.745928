import Goldbach1745928.V7.Spectral.Thm102Spec
import Goldbach1745928.V7.Spectral.Thm102Shell

/-!
# Spectral layer, Theorem 10.2: regular Maass part of a block (owner: yuju)

Plan step (d5a): ABL per fiber (`abl_cs`) + the weighted large sieve `reg_maass_weighted` on
both sides (cusp `∞` for the `m`-side, cusp `1/s` for the ABL pieces).
-/

noncomputable section

open Finset ComplexConjugate
open scoped Classical

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- Coefficients of an ABL piece: `n ↦ 1_{(n,a)=1} b(n n'')`. -/
def pieceCoef (a : ℤ) (b : ℕ → ℂ) (n'' : ℕ) (n : ℕ) : ℂ :=
  if Int.gcd n a = 1 then b (n * n'') else 0

lemma ablPiece_eq_maassLin {q : ℕ} (Dq : SpectralData q) (j : Dq.MaassIdx) (σ : SL2R)
    (a : ℤ) (N : ℝ) (b : ℕ → ℂ) (n'' : ℕ) :
    ablPiece a N b (Dq.ρ j σ) n'' = maassLin Dq j σ (N / n'') (pieceCoef a b n'') := by
  unfold ablPiece maassLin dyadicCoprime pieceCoef
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

lemma tsum_bound {J : Type} (f : J → ℝ) (hf : ∀ j, 0 ≤ f j) (B : ℝ)
    (h : ∀ F : Finset J, ∑ j ∈ F, f j ≤ B) : Summable f ∧ ∑' j, f j ≤ B :=
  ⟨summable_of_sum_le (fun j => hf j) h, Real.tsum_le_of_sum_le (fun j => hf j) h⟩

/-- Spectral weight on the regular spectrum, `0` on the exceptional one. -/
def regW (g : ℂ → ℂ) (x : ℂ) : ℝ :=
  if x.im = 0 then ‖g x‖ / ‖Complex.cosh (Real.pi * x)‖ else 0

lemma regW_nonneg (g : ℂ → ℂ) (x : ℂ) : 0 ≤ regW g x := by
  unfold regW; split_ifs <;> positivity

lemma im_zero_iff_regular {q : ℕ} (Dq : SpectralData q) (j : Dq.MaassIdx) :
    (Dq.κ j).im = 0 ↔ ¬ Dq.IsExceptional j := by
  unfold SpectralData.IsExceptional
  constructor
  · intro h; rw [h]; exact lt_irrefl 0
  · intro h
    rcases Dq.κ_spec j with h1 | h1
    · exact h1.1
    · exact absurd h1.2.1 h

/-- `∑_{j∈F} regW(κ_j) ‖λ_j‖² = ∑_{j∈F, regular} ‖λ_j‖²/‖cosh‖ · ‖g(κ_j)‖`. -/
lemma sum_regW {q : ℕ} (Dq : SpectralData q) (g : ℂ → ℂ) (F : Finset Dq.MaassIdx)
    (x : Dq.MaassIdx → ℂ) :
    ∑ j ∈ F, regW g (Dq.κ j) * ‖x j‖ ^ 2 =
      ∑ j ∈ F.filter (fun j => ¬ Dq.IsExceptional j),
        ‖x j‖ ^ 2 / ‖Complex.cosh (Real.pi * Dq.κ j)‖ * ‖g (Dq.κ j)‖ := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold regW
  by_cases h : ¬ Dq.IsExceptional j
  · rw [if_pos ((im_zero_iff_regular Dq j).mpr h), if_pos h]; ring
  · rw [if_neg (fun h' => h ((im_zero_iff_regular Dq j).mp h')), if_neg h, zero_mul]

/-- Large-sieve weight `64 Cb (1+|log Z|)(1 + Z + μM^{1+e}/(1+Z)) Cε ℓ`. -/
def regBd (Cb Z Cε μ e M ℓ : ℝ) : ℝ :=
  64 * Cb * (1 + |Real.log Z|) * (1 + Z + μ * M ^ (1 + e) / (1 + Z)) * (Cε * ℓ)

/-! ### Twisted pieces (wave 10)

`ABLFactorizationHyp` now bounds the left side by *twisted* pieces
`ablPieceTw a N b F (u n'') n''` with `‖u n'' n‖ ≤ 1`.  The twisted piece is the linear form of
`pieceCoefTw a b (u n'') n''`, whose `l2sq` is at most that of `pieceCoef a b n''`; so every
block bound keeps its untwisted right side. -/

/-- Twisted piece coefficients `n ↦ 1_{(n,a)=1} b(n n'') u(n)`. -/
def pieceCoefTw (a : ℤ) (b : ℕ → ℂ) (u : ℕ → ℂ) (n'' : ℕ) (n : ℕ) : ℂ :=
  pieceCoef a b n'' n * u n

lemma ablPieceTw_eq_sum (a : ℤ) (N : ℝ) (b : ℕ → ℂ) (F : ℤ → ℂ) (u : ℕ → ℂ) (n'' : ℕ) :
    ablPieceTw a N b F u n'' = ∑ n ∈ dyadic (N / n''), pieceCoefTw a b u n'' n * F n := by
  unfold ablPieceTw dyadicCoprime pieceCoefTw pieceCoef
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

lemma ablPieceTw_eq_maassLin {q : ℕ} (Dq : SpectralData q) (j : Dq.MaassIdx) (σ : SL2R)
    (a : ℤ) (N : ℝ) (b : ℕ → ℂ) (u : ℕ → ℂ) (n'' : ℕ) :
    ablPieceTw a N b (Dq.ρ j σ) u n'' = maassLin Dq j σ (N / n'') (pieceCoefTw a b u n'') := by
  rw [ablPieceTw_eq_sum]; rfl

lemma l2sq_pieceCoefTw_le (a : ℤ) (b : ℕ → ℂ) {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1) (n'' : ℕ)
    (M : ℝ) : l2sq M (pieceCoefTw a b u n'') ≤ l2sq M (pieceCoef a b n'') := by
  unfold l2sq pieceCoefTw
  refine Finset.sum_le_sum fun n _ => ?_
  rw [norm_mul, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hu n))

lemma regBd_mono {Cb Z Cε μ e M ℓ ℓ' : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hCε : 0 ≤ Cε)
    (hμ : 0 ≤ μ) (hM : 0 ≤ M) (h : ℓ ≤ ℓ') : regBd Cb Z Cε μ e M ℓ ≤ regBd Cb Z Cε μ e M ℓ' := by
  unfold regBd
  have := Real.rpow_nonneg hM (1 + e)
  have : 0 ≤ 1 + Z + μ * M ^ (1 + e) / (1 + Z) := by positivity
  gcongr

/-- (d5a) **Regular Maass part of a block**: ABL per fiber + weighted large sieve on both
sides. -/
theorem reg_block {q : ℕ} (Dq : SpectralData q) (σ : SL2R) (g : ℂ → ℂ)
    {Cb Z Cε μ e : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hCε : 0 ≤ Cε) (hμ : 0 ≤ μ)
    (h1 : ∀ r : ℝ, ‖g r‖ ≤ Cb * (1 + |Real.log Z|) / (1 + Z))
    (h2 : ∀ r : ℝ, max (2 * Z) 1 ≤ |r| → ‖g r‖ ≤ Cb * (|r| ^ (-(5 / 2 : ℝ)) + Z / |r| ^ 3))
    (hLS : ∀ τ : SL2R, (τ = 1 ∨ τ = σ) → ∀ K : ℝ, 1 ≤ K → ∀ M' : ℝ, 1 / 2 ≤ M' →
      ∀ a : ℕ → ℂ, ∀ F : Finset Dq.MaassIdx,
      ∑ j ∈ F.filter (fun j => ‖Dq.κ j‖ ≤ K),
          ‖maassLin Dq j τ M' a‖ ^ 2 / ‖Complex.cosh (Real.pi * Dq.κ j)‖ ≤
        Cε * (K ^ 2 + μ * M' ^ (1 + e)) * l2sq M' a)
    (a' : ℤ) (M N : ℝ) (hM : 1 / 2 ≤ M) (A B : ℕ → ℂ) {CA : ℝ} (hCA : 0 ≤ CA)
    (u : ℕ → ℕ → ℂ) (hu : TwistBounded u)
    (hABL : ∀ x : ℂ, (∀ n'' ∈ smoothDivisors a' (2 * (N / 2)),
        Summable (fun i => ind Dq.κ x i * ‖ablPieceTw a' (N / 2) B (Dq.ρ i σ) (u n'') n''‖ ^ 2)) →
      Summable (fun i => ind Dq.κ x i * ‖ablLeft a' (N / 2) B (Dq.ρ i σ)‖ ^ 2) ∧
      Real.sqrt (∑' i, ind Dq.κ x i * ‖ablLeft a' (N / 2) B (Dq.ρ i σ)‖ ^ 2) ≤
        CA * ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)), (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          Real.sqrt (∑' i, ind Dq.κ x i * ‖ablPieceTw a' (N / 2) B (Dq.ρ i σ) (u n'') n''‖ ^ 2))
    (F : Finset Dq.MaassIdx) :
    ∑ j ∈ F.filter (fun j => ¬ Dq.IsExceptional j),
        ‖g (Dq.κ j) / Complex.cosh (Real.pi * Dq.κ j)‖ *
          ‖conj (maassLin Dq j 1 M (fun m => conj (A m)))‖ *
          ‖ablLeft a' (N / 2) B (Dq.ρ j σ)‖ ≤
      CA * ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)), (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
        (Real.sqrt (regBd Cb Z Cε μ e M (l2sq M (fun m => conj (A m)))) *
          Real.sqrt (regBd Cb Z Cε μ e (N / 2 / n'') (l2sq (N / 2 / n'') (pieceCoef a' B n'')))) := by
  set S := smoothDivisors a' (2 * (N / 2))
  set φ : Dq.MaassIdx → ℂ := fun j =>
    if ¬ Dq.IsExceptional j then g (Dq.κ j) / Complex.cosh (Real.pi * Dq.κ j) else 0
  set U : ℕ → ℂ → ℝ := fun _ x => Real.sqrt (regW g x)
  have hl2 : ∀ M' c, 0 ≤ l2sq M' c := fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : ∀ n'' ∈ S, 1 / 2 ≤ N / 2 / n'' := by
    intro n'' hn
    simp only [S, smoothDivisors, Finset.mem_filter, Finset.mem_Icc] at hn
    have h1n : (1 : ℝ) ≤ n'' := by exact_mod_cast hn.1.1
    have hnN : (n'' : ℝ) ≤ N := by
      have := hn.1.2
      have h2 : (n'' : ℝ) ≤ ⌊2 * (N / 2)⌋₊ := by exact_mod_cast this
      have h3 : (⌊2 * (N / 2)⌋₊ : ℝ) ≤ 2 * (N / 2) := Nat.floor_le (by
        by_contra hneg; push Not at hneg
        have : ⌊2 * (N / 2)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega)
      linarith
    rw [le_div_iff₀ (by linarith)]; linarith
  -- weighted large sieve, finite form
  have hW : ∀ τ : SL2R, (τ = 1 ∨ τ = σ) → ∀ M' : ℝ, 1 / 2 ≤ M' → ∀ c : ℕ → ℂ,
      ∀ G : Finset Dq.MaassIdx,
      ∑ j ∈ G, regW g (Dq.κ j) * ‖maassLin Dq j τ M' c‖ ^ 2 ≤ regBd Cb Z Cε μ e M' (l2sq M' c) := by
    intro τ hτ M' hM' c G
    rw [sum_regW]
    exact reg_maass_weighted Dq τ g hCb hZ hCε hμ (by linarith) c h1 h2
      (fun K hK F => hLS τ hτ K hK M' hM' c F) G
  have hsq : ∀ x, Real.sqrt (regW g x) ^ 2 = regW g x := fun x => Real.sq_sqrt (regW_nonneg g x)
  -- the piece-side tsums
  have hP : ∀ n'' ∈ S, Summable (fun i => Real.sqrt (regW g (Dq.κ i)) ^ 2 *
        ‖ablPieceTw a' (N / 2) B (Dq.ρ i σ) (u n'') n''‖ ^ 2) ∧
      ∑' i, Real.sqrt (regW g (Dq.κ i)) ^ 2 * ‖ablPieceTw a' (N / 2) B (Dq.ρ i σ) (u n'') n''‖ ^ 2 ≤
        regBd Cb Z Cε μ e (N / 2 / n'') (l2sq (N / 2 / n'') (pieceCoef a' B n'')) := by
    intro n'' hn
    refine tsum_bound _ (fun i => by positivity) _ fun G => ?_
    simp_rw [hsq, ablPieceTw_eq_maassLin]
    exact (hW σ (Or.inr rfl) _ (hS n'' hn) _ G).trans (regBd_mono hCb hZ hCε hμ
      (by linarith [hS n'' hn]) (l2sq_pieceCoefTw_le a' B (hu n'') n'' _))
  have key := abl_cs Dq.κ S (fun n'' => (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2))
    (fun n'' => by positivity) CA hCA (fun j => ablLeft a' (N / 2) B (Dq.ρ j σ))
    (fun n'' j => ablPieceTw a' (N / 2) B (Dq.ρ j σ) (u n'') n'')
    (fun j => conj (maassLin Dq j 1 M (fun m => conj (A m)))) φ (regW g) U U
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    (fun j => by
      by_cases h : Dq.IsExceptional j
      · simp only [φ, h, not_true_eq_false, if_false, norm_zero]; exact regW_nonneg g _
      · simp only [φ, h, not_false_eq_true, if_true]
        unfold regW; rw [if_pos ((im_zero_iff_regular Dq j).mpr h), norm_div])
    (fun _ _ x => le_of_eq (Real.mul_self_sqrt (regW_nonneg g x)).symm)
    (fun n'' hn => (hP n'' hn).1) hABL F
  have eL : ∑ j ∈ F.filter (fun j => ¬ Dq.IsExceptional j),
        ‖g (Dq.κ j) / Complex.cosh (Real.pi * Dq.κ j)‖ *
          ‖conj (maassLin Dq j 1 M (fun m => conj (A m)))‖ *
          ‖ablLeft a' (N / 2) B (Dq.ρ j σ)‖ =
      ∑ j ∈ F, ‖φ j‖ * ‖conj (maassLin Dq j 1 M (fun m => conj (A m)))‖ *
          ‖ablLeft a' (N / 2) B (Dq.ρ j σ)‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [φ]; split_ifs <;> simp
  rw [eL]
  refine key.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n'' hn => ?_) hCA)
  refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_le_sqrt (hP n'' hn).2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  simp only [U]
  simp_rw [hsq, Complex.norm_conj]
  exact hW 1 (Or.inl rfl) M hM _ F

end Thm102S

end Goldbach1745928.V7.Spectral
