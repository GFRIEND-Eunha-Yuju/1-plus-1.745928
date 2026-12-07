import Goldbach1745928.V7.Spectral.Thm102Num

/-!
# Spectral layer, Theorem 10.2: norms of the block coefficients (owner: yuju)

* `l2sq_unimod`: `‖A‖² ≤ 3M` for unimodular `A`, `M ≥ 1/2`.
* `norm_phaseN_le`: `|phaseN …| ≤ |b_{n,r,s}|`.
* `sum_rs_l2_piece`: `∑_{r,s} ‖pieceCoef(phaseN …)‖² ≤ ‖b̃(n'')‖²`.
* `bTilde_le_one`: `‖b̃(n'')‖² ≤ ‖b‖²`.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma card_dyadic_le3 {M : ℝ} (hM : 1 / 2 ≤ M) : ((dyadic M).card : ℝ) ≤ 3 * M := by
  unfold dyadic
  rw [Nat.card_Ioc]
  have h1 := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * M)
  have h2 := Nat.lt_floor_add_one M
  have h3 : ⌊M⌋₊ ≤ ⌊2 * M⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.cast_sub h3]
  linarith

lemma l2sq_unimod {M : ℝ} (hM : 1 / 2 ≤ M) (A : ℕ → ℂ) (hA : ∀ m, ‖A m‖ = 1) :
    l2sq M A ≤ 3 * M := by
  unfold l2sq
  simp only [hA, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact card_dyadic_le3 hM

lemma norm_phaseN_le (b : ℕ → ℕ → ℕ → ℂ) (w : ℝ → ℝ → ℝ → ℂ) (hw : ∀ x y z, ‖w x y z‖ ≤ 1)
    (a' a : ℤ) (C M N : ℝ) (j k : ℤ) (ℓ r s n : ℕ) :
    ‖phaseN b w a' a C M N j k ℓ r s n‖ ≤ ‖b n r s‖ := by
  unfold phaseN
  simp only [norm_mul, Kl.norm_eAdd, norm_eT, mul_one]
  calc ‖b n r s‖ * ‖w n r s‖ ≤ ‖b n r s‖ * 1 :=
        mul_le_mul_of_nonneg_left (hw _ _ _) (norm_nonneg _)
    _ = _ := mul_one _

lemma mem_dyadic_piece {N : ℝ} (hN : 0 ≤ N) {n'' n : ℕ} (hn'' : 1 ≤ n'')
    (hn : n ∈ dyadic (N / 2 / n'')) : n ∈ Icc 1 ⌊N⌋₊ := by
  simp only [dyadic, Finset.mem_Ioc] at hn
  refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
  have h1 : (n : ℝ) ≤ ⌊2 * (N / 2 / n'')⌋₊ := by exact_mod_cast hn.2
  have h2 := Nat.floor_le (show 0 ≤ 2 * (N / 2 / n'') by positivity)
  have h3 : 2 * (N / 2 / n'') ≤ N := by
    have : (1 : ℝ) ≤ n'' := by exact_mod_cast hn''
    rw [show 2 * (N / 2 / n'') = N / n'' by ring]
    exact div_le_self hN this
  exact Nat.le_floor (by linarith)

lemma dyadic_sub_Icc {R : ℝ} (_hR : 0 ≤ R) : dyadic R ⊆ Icc 1 ⌊2 * R⌋₊ := by
  intro r hr
  simp only [dyadic, Finset.mem_Ioc] at hr
  exact Finset.mem_Icc.mpr ⟨by omega, hr.2⟩

/-- `∑_{r,s} ‖pieceCoef(phaseN …)‖² ≤ ‖b̃(n'')‖²`. -/
theorem sum_rs_l2_piece (b : ℕ → ℕ → ℕ → ℂ) (w : ℝ → ℝ → ℝ → ℂ)
    (hw : ∀ x y z, ‖w x y z‖ ≤ 1) (a' a : ℤ) (C M : ℝ) {N R S : ℝ} (hN : 0 ≤ N) (hR : 0 ≤ R)
    (hS : 0 ≤ S) (j k : ℤ) (ℓ : ℕ) {n'' : ℕ} (hn'' : 1 ≤ n'') :
    ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
        l2sq (N / 2 / n'') (pieceCoef a' (phaseN b w a' a C M N j k ℓ r s) n'') ≤
      bTildeNormSq b N R S n'' := by
  unfold bTildeNormSq l2sq
  have hpt : ∀ r s n, ‖pieceCoef a' (phaseN b w a' a C M N j k ℓ r s) n'' n‖ ^ 2 ≤
      ‖b (n * n'') r s‖ ^ 2 := by
    intro r s n
    unfold pieceCoef
    split_ifs
    · exact pow_le_pow_left₀ (norm_nonneg _) (norm_phaseN_le b w hw _ _ _ _ _ _ _ _ _ _ _) 2
    · simp
  calc ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
        ∑ n ∈ dyadic (N / 2 / n''), ‖pieceCoef a' (phaseN b w a' a C M N j k ℓ r s) n'' n‖ ^ 2
      ≤ ∑ r ∈ Icc 1 ⌊2 * R⌋₊, ∑ s ∈ Icc 1 ⌊2 * S⌋₊, ∑ n ∈ Icc 1 ⌊N⌋₊,
          ‖b (n * n'') r s‖ ^ 2 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (dyadic_sub_Icc hR)
          (fun _ _ _ => by positivity)).trans' (Finset.sum_le_sum fun r _ => ?_)
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.filter_subset _ _).trans (dyadic_sub_Icc hS))
          (fun _ _ _ => by positivity)).trans' (Finset.sum_le_sum fun s _ => ?_)
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => mem_dyadic_piece hN hn'' hn) (fun _ _ _ => by positivity)).trans'
          (Finset.sum_le_sum fun n _ => hpt r s n)
    _ = _ := by
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        rw [Finset.sum_comm]

/-- `‖b̃(n'')‖² ≤ ‖b‖²` (`b` supported on `n ≤ N`). -/
theorem bTilde_le_one {b : ℕ → ℕ → ℕ → ℂ} {N R S : ℝ} (hb : QuintSupport N R S b)
    {n'' : ℕ} (hn'' : 1 ≤ n'') :
    bTildeNormSq b N R S n'' ≤ bTildeNormSq b N R S 1 := by
  unfold bTildeNormSq
  simp only [mul_one]
  set f : ℕ → ℝ := fun m => ∑ r ∈ Icc 1 ⌊2 * R⌋₊, ∑ s ∈ Icc 1 ⌊2 * S⌋₊, ‖b m r s‖ ^ 2
  have hf : ∀ m, 0 ≤ f m := fun m => by positivity
  change ∑ n ∈ Icc 1 ⌊N⌋₊, f (n * n'') ≤ ∑ n ∈ Icc 1 ⌊N⌋₊, f n
  have hz : ∀ m, ⌊N⌋₊ < m → f m = 0 := by
    intro m hm
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    by_contra h
    have hne : b m r s ≠ 0 := by intro h0; apply h; simp [h0]
    have := (hb m r s hne).2.1
    have : m ≤ ⌊N⌋₊ := Nat.le_floor this
    omega
  calc ∑ n ∈ Icc 1 ⌊N⌋₊, f (n * n'') =
        ∑ n ∈ (Icc 1 ⌊N⌋₊).filter (fun n => n * n'' ≤ ⌊N⌋₊), f (n * n'') := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs with h
        · rfl
        · rw [hz _ (by omega)]
    _ = ∑ m ∈ ((Icc 1 ⌊N⌋₊).filter (fun n => n * n'' ≤ ⌊N⌋₊)).image (· * n''), f m := by
        rw [Finset.sum_image]
        intro x _ y _ h
        exact Nat.eq_of_mul_eq_mul_right (by omega) h
    _ ≤ ∑ n ∈ Icc 1 ⌊N⌋₊, f n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hf _
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
        have := (Finset.mem_Icc.mp hn1).1
        exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), hn2⟩

end Thm102S

end Goldbach1745928.V7.Spectral
