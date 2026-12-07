import Goldbach1745928.V7.Lichtman.DispersionWmAux10
import Goldbach1745928.V7.Lichtman.DispersionWbAux5

/-!
# `LeafWmain` helpers XI: `|Ymain - Xmain|` as a sum over `(q, e, f)`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

theorem wm_abs_sum_le_of {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h : ∀ i ∈ s, |f i| ≤ g i) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, g i :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

theorem wm_total_le (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R Cl x : ℝ)
    (hN : 1 ≤ N) (hS : 1 / 2 ≤ S) (hR : 1 / 2 ≤ R) (hz : 0 < z0 x)
    (hα : ∀ n, |α n| ≤ 1) (hαr : ∀ n, α n ≠ 0 → AllPrimeFactorsGt (z0 x) n)
    (hc : ∀ e s, |c e s| ≤ 1) (hc' : ∀ f r, |c' f r| ≤ 1)
    (hcs : ∀ e s, c e s ≠ 0 → AllPrimeFactorsGt (z0 x) s ∧ (e * s).Coprime a.natAbs)
    (hc'r : ∀ f r, c' f r ≠ 0 → AllPrimeFactorsGt (z0 x) r ∧ (f * r).Coprime a.natAbs)
    (hκ : 0 ≤ M * dyadicCutoffMass) (hh : 0 ≤ N / Real.log x ^ Cl) {W Λ : ℝ}
    (hWn : ∀ n ∈ dyadic N, (n.primeFactors.card : ℝ) ≤ W)
    (hWρ : ∀ s ∈ dyadic S, ∀ r ∈ dyadic R, ((s * r).primeFactors.card : ℝ) ≤ W)
    (hWℓ : ∀ q ∈ qSetA a Q, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∀ s ∈ dyadic S, ∀ r ∈ dyadic R,
      ((q * (e * f) * (s * r)).primeFactors.card : ℝ) ≤ W)
    (hΛS : ∑ n ∈ dyadic S, (n.divisors.card : ℝ) / n ≤ Λ)
    (hΛR : ∑ n ∈ dyadic R, (n.divisors.card : ℝ) / n ≤ Λ) :
    |Ymain α c c' a N M Q E F S R Cl x - Xmain α c c' a N M Q E F S R| ≤
      ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        (81 * ((M * dyadicCutoffMass) * wmV α N (q * (e * f)) / (q * (e * f) : ℕ)) +
          81 * ((M * dyadicCutoffMass) * wmEa N (N / Real.log x ^ Cl) (z0 x) W (q * (e * f)) /
            (q * (e * f) : ℕ)) +
          (M * dyadicCutoffMass) * ((q * (e * f)).divisors.card : ℝ) /
            (((q * (e * f) : ℕ) : ℝ) * (q * (e * f) : ℕ)) *
            (9 * (16 * W * (N + 1) * N / z0 x) + 4 * (N + 1) ^ 2 * (16 * W / z0 x)) * Λ ^ 2) := by
  set κ := M * dyadicCutoffMass
  set z := z0 x
  set c₃ := 16 * W * (N + 1) * N / z
  set c₄ := 4 * (N + 1) ^ 2
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hW0 : 0 ≤ W := by
    obtain ⟨n, hn⟩ : (dyadic N).Nonempty := by
      refine ⟨⌊N⌋₊ + 1, ?_⟩
      unfold dyadic; rw [mem_Ioc]
      refine ⟨by omega, Nat.le_floor ?_⟩
      have := Nat.floor_le hN0; push_cast; linarith
    exact (Nat.cast_nonneg _).trans (hWn n hn)
  have hc₃ : 0 ≤ c₃ := by positivity
  have hc₄ : 0 ≤ c₄ := by positivity
  unfold Ymain Xmain
  simp only [← sum_sub_distrib]
  refine wm_abs_sum_le_of fun q hq => wm_abs_sum_le_of fun e he => wm_abs_sum_le_of fun f hf => ?_
  have hℓ : 1 ≤ q * (e * f) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
    (wb_pos_of_mem_dyadic (mem_filter.mp hq).1).ne' (Nat.mul_ne_zero
      (wb_pos_of_mem_dyadic he).ne' (wb_pos_of_mem_dyadic hf).ne'))
  set ℓ := q * (e * f)
  have hV0 := wm_V_nonneg α N ℓ
  have hEa : 0 ≤ wmEa N (N / Real.log x ^ Cl) z W ℓ := by unfold wmEa; positivity
  have htℓ : (0 : ℝ) ≤ (ℓ.divisors.card : ℝ) := Nat.cast_nonneg _
  refine (wm_abs_sum_le_of fun s₁ hs₁ => wm_abs_sum_le_of fun r₁ hr₁ =>
    (wm_abs_sum_le_of fun s₂ hs₂ => wm_abs_sum_le_of fun r₂ hr₂ => ?_).trans
      (wm_layerA hS hR hz hκ hV0 hEa (mul_nonneg htℓ (Nat.cast_nonneg _)) hc₃ hc₄ hℓ
        (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (wb_pos_of_mem_dyadic hs₁).ne'
          (wb_pos_of_mem_dyadic hr₁).ne')) (hWℓ q hq e he f hf s₁ hs₁ r₁ hr₁))).trans
    (wm_layerB hS hR hΛS hΛR hκ hV0 hEa htℓ (by positivity) hℓ)
  · -- the per-tuple bound
    set lam := c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)
    have hBt0 : 0 ≤ wmBt κ (wmV α N ℓ) (wmEa N (N / Real.log x ^ Cl) z W ℓ)
        ((ℓ.divisors.card : ℝ) * ((s₁ * r₁).divisors.card : ℝ)) c₃ c₄ z ℓ (s₁ * r₁)
        (s₂ * r₂) := by
      unfold wmBt
      have := wmBad_nonneg z ℓ (s₁ * r₁) (s₂ * r₂)
      positivity
    by_cases hl : lam = 0
    · rw [hl]; simp only [zero_mul, sub_self, abs_zero]; exact hBt0
    have hl1 : |lam| ≤ 1 := by
      simp only [lam, abs_mul]
      have h1 := mul_le_one₀ (hc e s₁) (abs_nonneg _) (hc' f r₁)
      have h2 := mul_le_one₀ (hc e s₂) (abs_nonneg _) (hc' f r₂)
      exact mul_le_one₀ h1 (by positivity) h2
    have n1 : c e s₁ ≠ 0 := fun h => hl (by simp only [lam, h]; ring)
    have n2 : c' f r₁ ≠ 0 := fun h => hl (by simp only [lam, h]; ring)
    have n3 : c e s₂ ≠ 0 := fun h => hl (by simp only [lam, h]; ring)
    have n4 : c' f r₂ ≠ 0 := fun h => hl (by simp only [lam, h]; ring)
    obtain ⟨u1, v1⟩ := hcs e s₁ n1
    obtain ⟨u2, v2⟩ := hc'r f r₁ n2
    obtain ⟨u3, v3⟩ := hcs e s₂ n3
    obtain ⟨u4, v4⟩ := hc'r f r₂ n4
    have ha₁ : (s₁ * r₁).Coprime a.natAbs :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_left v1) (Nat.Coprime.coprime_mul_left v2)
    have ha₂ : (s₂ * r₂).Coprime a.natAbs :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_left v3) (Nat.Coprime.coprime_mul_left v4)
    have key := wm_tuple_le α hα hz hαr hN0 a Cl x hℓ
      (Nat.mul_ne_zero (wb_pos_of_mem_dyadic hs₁).ne' (wb_pos_of_mem_dyadic hr₁).ne')
      (Nat.mul_ne_zero (wb_pos_of_mem_dyadic hs₂).ne' (wb_pos_of_mem_dyadic hr₂).ne')
      (allPrimeFactorsGt_mul u1 u2) (allPrimeFactorsGt_mul u3 u4) ha₁ ha₂ hh hWn
      (hWρ s₁ hs₁ r₁ hr₁) (hWρ s₂ hs₂ r₂ hr₂) hκ
    rw [mul_assoc lam _ (aCop α N _ * aCop α N _), ← mul_sub, abs_mul]
    have key' : |(∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
        (if goodK a N Cl x ℓ (s₁ * r₁) (s₂ * r₂) n₁ n₂ then κ / ((ℓ * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ)
          else 0)) -
      κ * (((ℓ * (s₁ * r₁)) * (ℓ * (s₂ * r₂))).totient : ℝ) /
        ((((ℓ * (s₁ * r₁)) * (ℓ * (s₂ * r₂)) : ℕ) : ℝ) * ((ℓ * (s₁ * r₁)).totient : ℝ) *
          ((ℓ * (s₂ * r₂)).totient : ℝ)) *
        (aCop α N (ℓ * (s₁ * r₁)) * aCop α N (ℓ * (s₂ * r₂)))| ≤
        wmBt κ (wmV α N ℓ) (wmEa N (N / Real.log x ^ Cl) z W ℓ)
          ((ℓ.divisors.card : ℝ) * ((s₁ * r₁).divisors.card : ℝ)) c₃ c₄ z ℓ (s₁ * r₁)
          (s₂ * r₂) := by
      unfold wmBt
      refine key.trans (le_of_eq ?_)
      simp only [c₃, c₄]
    have := mul_le_mul hl1 key' (abs_nonneg _) zero_le_one
    rw [one_mul] at this
    exact this
end

end Goldbach1745928.V7.Lichtman
