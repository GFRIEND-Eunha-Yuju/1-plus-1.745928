import Goldbach1745928.V7.Lichtman.DispersionWmAux8

/-!
# `LeafWmain` helpers IX: elementary tuple sums

* `wm_sum_inv_sr_le` : `Σ_{s∼S, r∼R} 1/(sr) ≤ 9`;
* `wm_sum_bad_le` : `Σ_{s,r} Bad(ℓ,ρ₁,sr)/(sr) ≤ 16 ω(ℓρ₁)/z`;
* `wm_sum_tau_div_le` : `Σ_{n∼X} τ(n)/n ≤ (1 + log 2X)²`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wm_sum_inv_sr_le {S R : ℝ} (hS : 1 / 2 ≤ S) (hR : 1 / 2 ≤ R) :
    ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, (1 : ℝ) / ((s * r : ℕ) : ℝ) ≤ 9 := by
  have h1 := sum_dyadic_inv_le hS
  have h2 := sum_dyadic_inv_le hR
  have e : ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, (1 : ℝ) / ((s * r : ℕ) : ℝ) =
      (∑ s ∈ dyadic S, (1 : ℝ) / s) * ∑ r ∈ dyadic R, (1 : ℝ) / r := by
    rw [sum_mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
    push_cast; rw [one_div_mul_one_div]
  rw [e]
  have h0 : 0 ≤ ∑ r ∈ dyadic R, (1 : ℝ) / r := sum_nonneg fun _ _ => by positivity
  nlinarith [sum_nonneg fun s (_ : s ∈ dyadic S) => (show (0 : ℝ) ≤ 1 / s by positivity)]

theorem wm_inv_le_of_mem {S : ℝ} (hS : 1 / 2 ≤ S) {s : ℕ} (hs : s ∈ dyadic S) :
    (1 : ℝ) / s ≤ 1 / S := by
  have := ((mem_dyadic (by linarith)).mp hs).1
  exact one_div_le_one_div_of_le (by linarith) this.le

theorem wm_sum_bad_le {S R : ℝ} (hS : 1 / 2 ≤ S) (hR : 1 / 2 ≤ R) {z : ℝ} (hz : 0 < z)
    (ℓ ρ₁ : ℕ) :
    ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, wmBad z ℓ ρ₁ (s * r) / ((s * r : ℕ) : ℝ) ≤
      16 * ((ℓ * ρ₁).primeFactors.card : ℝ) / z := by
  have hS0 : 0 < S := by linarith
  have hR0 : 0 < R := by linarith
  unfold wmBad
  have hpt : ∀ s ∈ dyadic S, ∀ r ∈ dyadic R,
      (∑ p ∈ (ℓ * ρ₁).primeFactors, (if p ∣ s * r ∧ z < p then (1 : ℝ) else 0)) /
        ((s * r : ℕ) : ℝ) ≤ ∑ p ∈ (ℓ * ρ₁).primeFactors,
          (if z < p then (1 / (S * R)) * (if p ∣ s * r then (1 : ℝ) else 0) else 0) := by
    intro s hs r hr
    rw [sum_div]
    refine sum_le_sum fun p _ => ?_
    have hsr : (1 : ℝ) / ((s * r : ℕ) : ℝ) ≤ 1 / (S * R) := by
      have a := wm_inv_le_of_mem hS hs
      have b := wm_inv_le_of_mem hR hr
      push_cast
      rw [← one_div_mul_one_div, ← one_div_mul_one_div]
      exact mul_le_mul a b (by positivity) (by positivity)
    split_ifs with h1 h2 h3 <;> first | (simp only [zero_div]; positivity) | skip
    · simpa using hsr
    · exact absurd h1.1 h3
    · exact absurd h1.2 h2
  refine (sum_le_sum fun s hs => sum_le_sum fun r hr => hpt s hs r hr).trans ?_
  refine le_trans (le_of_eq (sum_congr rfl fun s _ => sum_comm)) ?_
  rw [sum_comm]
  calc _ ≤ ∑ p ∈ (ℓ * ρ₁).primeFactors, 16 / z := by
        refine sum_le_sum fun p hp => ?_
        have hp' := (Nat.mem_primeFactors.mp hp).1
        by_cases hzp : z < p
        · simp only [if_pos hzp]
          simp_rw [← mul_sum]
          have := wm_sum_dyadic_dvd_mul_le hS hR hp'
          have hpR : (0 : ℝ) < p := by linarith
          calc 1 / (S * R) * ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, (if p ∣ s * r then (1 : ℝ) else 0)
              ≤ 1 / (S * R) * (16 * (S * R) / p) := by gcongr
            _ = 16 / p := by field_simp
            _ ≤ 16 / z := by gcongr
        · simp only [if_neg hzp, sum_const_zero]; positivity
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem wm_sum_tau_div_le {X : ℝ} (hX : 1 / 2 ≤ X) :
    ∑ n ∈ dyadic X, (n.divisors.card : ℝ) / n ≤ (1 + Real.log (2 * X)) ^ 2 := by
  have hsub : dyadic X ⊆ Icc 1 ⌊2 * X⌋₊ := by
    intro n hn
    unfold dyadic at hn
    rw [mem_Ioc] at hn
    exact mem_Icc.mpr ⟨by omega, hn.2⟩
  have h := DivMoment.sum_card_divisors_pow_div_le 1 (x := 2 * X) (by linarith)
  simp only [pow_one] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
  simpa using h

end

end Goldbach1745928.V7.Lichtman
