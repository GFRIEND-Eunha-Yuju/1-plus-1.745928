import Goldbach1745928.V7.Spectral.Thm102Levels
import Goldbach1745928.V7.Spectral.Thm102Exc95One
import Goldbach1745928.V7.Spectral.ExceptionalLS
import Goldbach1745928.V7.Spectral.Exceptional95

/-!
# Spectral layer, Theorem 10.2: exceptional `m`-side over levels, both ranges of `M`
(owner: yuju)

`excM_sum_levels`: for `Q ≥ 1`, `X ≥ 1`, `M ≥ 1/2`, summability at each level
`q ∈ (Q, 16Q]` and
`∑_q excMq ≤ (1 + |τ|/2 · H)² Cε (QM)^ε (1 + (M X²/(Q+M)²)^θ)(Q+M) M · 4`
(`M ≥ 1`: Abel + Theorem 9.5; `M < 1`: `dyadic M = {1}` and `exc95_one`).
-/

noncomputable section

open Finset ComplexConjugate
open scoped Classical

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma dyadic_of_lt_one {M : ℝ} (h1 : 1 / 2 ≤ M) (h2 : M < 1) : dyadic M = {1} := by
  have e1 : ⌊M⌋₊ = 0 := Nat.floor_eq_zero.mpr h2
  have e2 : ⌊2 * M⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; constructor <;> push_cast <;> linarith
  unfold dyadic; rw [e1, e2]; rfl

lemma eT_one (τ : ℝ) : eT τ (Real.sqrt ((1 : ℕ) : ℝ)) = 1 := by
  simp [eT]

/-- Harmonic sum bound used for the Abel factor: `H ≤ 1` for `M ≥ 1`. -/
lemma harm_le {M : ℝ} (hM : 1 ≤ M) :
    ∑ i ∈ Ioc ⌊M⌋₊ (⌊2 * M⌋₊ - 1), (1 / (i : ℝ)) ≤ 1 := by
  obtain ⟨ha, hlt⟩ := floor_lt_floor_two hM
  have hf := Nat.lt_floor_add_one M
  have h1 : ∀ i ∈ Ioc ⌊M⌋₊ (⌊2 * M⌋₊ - 1), (1 / (i : ℝ)) ≤ 1 / M := by
    intro i hi
    have : ⌊M⌋₊ + 1 ≤ i := (Finset.mem_Ioc.mp hi).1
    have : (⌊M⌋₊ : ℝ) + 1 ≤ i := by exact_mod_cast this
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
  have h2 : ((⌊2 * M⌋₊ - 1 - ⌊M⌋₊ : ℕ) : ℝ) ≤ M := by
    have e : ⌊2 * M⌋₊ - 1 - ⌊M⌋₊ + (⌊M⌋₊ + 1) = ⌊2 * M⌋₊ := by omega
    have := congrArg (fun n : ℕ => (n : ℝ)) e
    push_cast at this
    have := Nat.floor_le (show (0 : ℝ) ≤ 2 * M by linarith)
    linarith
  calc ((⌊2 * M⌋₊ - 1 - ⌊M⌋₊ : ℕ) : ℝ) * (1 / M) ≤ M * (1 / M) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 1 := by field_simp

/-- At `M < 1`, the twisted form is the point value at `n = 1`. -/
lemma excMq_one (D : SpectralFamily) (q : ℕ) {M : ℝ} (h1 : 1 / 2 ≤ M) (h2 : M < 1)
    (τ : ℝ) (j : (D q).MaassIdx) :
    maassLin (D q) j 1 M (fun m => conj (eT τ (Real.sqrt m))) = (D q).ρ j 1 1 := by
  unfold maassLin
  rw [dyadic_of_lt_one h1 h2, Finset.sum_singleton]
  show conj (eT τ (Real.sqrt ((1 : ℕ) : ℝ))) * _ = _
  rw [eT_one]; simp

/-- **Exceptional `m`-side over levels** for all `M ≥ 1/2`. -/
theorem excM_sum_levels {D : SpectralFamily} (hK : KuznetsovHyp D) (hKS : KimSarnakHyp D)
    (hLS : SpectralLargeSieve D) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ Q X M τ : ℝ, 1 ≤ Q → 1 ≤ X → 1 / 2 ≤ M →
      (∀ q ∈ Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, Summable (fun j => if (D q).IsExceptional j then
        X ^ (4 * ((D q).κ j).im) *
          ‖maassLin (D q) j 1 M (fun m => conj (eT τ (Real.sqrt m)))‖ ^ 2 else 0)) ∧
      ∑ q ∈ Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, excMq D q X M τ ≤
        C * (1 + |τ|) ^ 2 * ((Q * M) ^ ε * (1 + (M * X ^ 2 / (Q + M) ^ 2) ^ (7 / 32 : ℝ)) *
          (Q + M) * M) := by
  intro ε hε
  obtain ⟨C95, h95⟩ := exceptional_average_interval_of_LS hK hKS hLS ε hε
  obtain ⟨C1, h1⟩ := exc95_one hK hKS (maassLS_of hLS) (holoLS_of hLS) (eisLS_of hLS) ε hε
  set K := max C95 0 + 16 * 2 ^ ε * max C1 0
  refine ⟨K, by positivity, fun Q X M τ hQ hX hM => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hQ0 : 0 < Q := by linarith
  have hM0 : 0 < M := by linarith
  set θ : ℝ := 7 / 32
  set y : ℝ := M * X ^ 2 / (Q + M) ^ 2
  set P : ℝ := (Q * M) ^ ε * (1 + y ^ θ) * (Q + M) * M
  have hP : 0 ≤ P := by positivity
  have hτ : 1 ≤ (1 + |τ|) ^ 2 := by nlinarith [abs_nonneg τ]
  have hKP : ∀ C' : ℝ, C' ≤ K → C' * P ≤ K * (1 + |τ|) ^ 2 * P := by
    intro C' hC'
    calc C' * P ≤ K * P := mul_le_mul_of_nonneg_right hC' hP
      _ = K * 1 * P := by ring
      _ ≤ K * (1 + |τ|) ^ 2 * P := by gcongr
  rcases le_or_gt 1 M with hM1 | hM1
  · obtain ⟨hs, hb⟩ := excM_levels (D := D) (Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊) hM1 hX0 τ (B := C95 * P)
      (fun F N₁ h1' h2' => (h95 Q X M hQ hX hM1 N₁ h1' h2' F).trans (le_of_eq (by ring)))
    refine ⟨hs, hb.trans ?_⟩
    have hH := harm_le hM1
    have h2 : (1 + |-τ / 2| * ∑ i ∈ Ioc ⌊M⌋₊ (⌊2 * M⌋₊ - 1), (1 / (i : ℝ))) ^ 2 ≤
        (1 + |τ|) ^ 2 := by
      have h0 : 0 ≤ ∑ i ∈ Ioc ⌊M⌋₊ (⌊2 * M⌋₊ - 1), (1 / (i : ℝ)) := by positivity
      have : |-τ / 2| * ∑ i ∈ Ioc ⌊M⌋₊ (⌊2 * M⌋₊ - 1), (1 / (i : ℝ)) ≤ |τ| := by
        have e : |-τ / 2| = |τ| / 2 := by rw [abs_div, abs_neg]; norm_num
        rw [e]; nlinarith [abs_nonneg τ]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc _ ≤ (1 + |-τ / 2| * ∑ i ∈ Ioc ⌊M⌋₊ (⌊2 * M⌋₊ - 1), (1 / (i : ℝ))) ^ 2 *
            (max C95 0 * P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
            (by positivity)
      _ ≤ (1 + |τ|) ^ 2 * (max C95 0 * P) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = max C95 0 * P * (1 + |τ|) ^ 2 := by ring
      _ ≤ K * P * (1 + |τ|) ^ 2 := by
          gcongr; exact le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · -- `M < 1`: point sum at `n = 1`
    have hpt : ∀ F : (q : ℕ) → Finset (D q).MaassIdx, ∑ q ∈ Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊,
        ∑ j ∈ F q, (if (D q).IsExceptional j then X ^ (4 * ((D q).κ j).im) *
          ‖maassLin (D q) j 1 M (fun m => conj (eT τ (Real.sqrt m)))‖ ^ 2 else 0) ≤
        C1 * Q ^ ε * (1 + (X ^ 2 / Q ^ 2) ^ θ) * Q := by
      intro F
      refine le_trans (le_of_eq ?_) (h1 Q X hQ hX F)
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by rw [excMq_one D q hM hM1 τ j]
    obtain ⟨hs, hb⟩ := sum_tsum_le_of_finite (J := fun q => (D q).MaassIdx) _ _
      (fun q j => by
        split_ifs
        · exact mul_nonneg (Real.rpow_nonneg hX0 _) (sq_nonneg _)
        · exact le_rfl) hpt
    refine ⟨hs, hb.trans ?_⟩
    have hC1 : 0 ≤ (1 + (X ^ 2 / Q ^ 2) ^ θ) := by positivity
    have e1 : Q ^ ε ≤ 2 ^ ε * (Q * M) ^ ε := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow hQ0.le (by nlinarith) hε.le
    have e2 : 1 + (X ^ 2 / Q ^ 2) ^ θ ≤ 8 * (1 + y ^ θ) := by
      have hy : X ^ 2 / Q ^ 2 ≤ 8 * y := by
        simp only [y]
        rw [div_le_iff₀ (by positivity)]
        have hQM : (Q + M) ^ 2 ≤ 4 * Q ^ 2 := by nlinarith
        have : 8 * (M * X ^ 2 / (Q + M) ^ 2) * Q ^ 2 ≥ X ^ 2 := by
          rw [ge_iff_le, show 8 * (M * X ^ 2 / (Q + M) ^ 2) * Q ^ 2 =
            8 * M * X ^ 2 * Q ^ 2 / (Q + M) ^ 2 by ring, le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg X, mul_nonneg (sq_nonneg X) (sq_nonneg Q)]
        linarith
      have h8 : (8 * y) ^ θ ≤ 8 * y ^ θ := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        have : (8 : ℝ) ^ θ ≤ 8 := by
          apply Real.rpow_le_self_of_one_le (by norm_num) (by norm_num [θ])
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have := Real.rpow_le_rpow (by positivity) hy (by norm_num [θ] : (0 : ℝ) ≤ θ)
      linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ y by positivity) θ]
    have e3 : Q ≤ 2 * ((Q + M) * M) := by nlinarith
    have : C1 * Q ^ ε * (1 + (X ^ 2 / Q ^ 2) ^ θ) * Q ≤ (16 * 2 ^ ε * max C1 0) * P := by
      have hC : C1 ≤ max C1 0 := le_max_left _ _
      calc C1 * Q ^ ε * (1 + (X ^ 2 / Q ^ 2) ^ θ) * Q
          ≤ max C1 0 * (2 ^ ε * (Q * M) ^ ε) * (8 * (1 + y ^ θ)) * (2 * ((Q + M) * M)) := by
            gcongr
      _ = _ := by simp only [P]; ring
    refine this.trans (hKP _ ?_)
    exact le_add_of_nonneg_left (le_max_right _ _)

end Thm102S

end Goldbach1745928.V7.Spectral
