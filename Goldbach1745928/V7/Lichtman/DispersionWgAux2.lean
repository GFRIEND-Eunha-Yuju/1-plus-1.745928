import Goldbach1745928.V7.Lichtman.DispersionWgAux1

/-! # `LeafWgood`, auxiliary 2: rapid decay of the Poisson tail beyond a real cutoff -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform

noncomputable section

/-- `‖∑_{|h| > ⌊H⌋} t ψ̂₀(th) e(hy)‖ ≤ C/(1+tH)^k` for real `H ≥ 0`. -/
theorem wg_tail_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ y : ℝ, ∀ H : ℝ, 0 ≤ H →
      ‖∑' h : ℤ, dyadicPoissonTail t y ⌊H⌋₊ h‖ ≤ C / (1 + t * H) ^ k := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k + 2)
  refine ⟨2 * C, by positivity, fun t ht y H hH0 ↦ ?_⟩
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hp (h : ℤ) :
      ‖dyadicPoissonTail t y ⌊H⌋₊ h‖ ≤
        (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ ⌊H⌋₊
    · simp only [dyadicPoissonTail, if_pos hh, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne : h ≠ 0 := by intro hz; subst h; simp at hh
      have hH : H ≤ |(h : ℝ)| := by
        have h1 : ⌊H⌋₊ + 1 ≤ h.natAbs := by omega
        have h2 : H < (⌊H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one H
        have h3 : ((⌊H⌋₊ + 1 : ℕ) : ℝ) ≤ (h.natAbs : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_natAbs, Int.cast_abs] at h3
        push_cast at h3
        linarith
      have hbase : 1 + t * H ≤ 1 + |t * (h : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : (1 + t * H) ^ k ≤ (1 + |t * (h : ℝ)|) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [dyadicPoissonTail, if_neg hh, dyadicCutoffPoissonRemainder,
        if_neg hne, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one, poissonNonzeroDecay]
      calc
        _ ≤ t * (C / (1 + |t * (h : ℝ)|) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = (C * t / (1 + |t * (h : ℝ)|) ^ 2) /
            (1 + |t * (h : ℝ)|) ^ k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C * t / (1 + |t * (h : ℝ)|) ^ 2) / (1 + t * H) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by ring
  have hn : Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t y ⌊H⌋₊ h‖) :=
    (hs.mul_left (C / (1 + t * H) ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hp
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  calc
    _ ≤ ∑' h : ℤ, (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hp (hs.mul_left _)
    _ = (C / (1 + t * H) ^ k) * ∑' h : ℤ, poissonNonzeroDecay t h :=
      tsum_mul_left
    _ ≤ (C / (1 + t * H) ^ k) * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end

end Goldbach1745928.V7.Lichtman
