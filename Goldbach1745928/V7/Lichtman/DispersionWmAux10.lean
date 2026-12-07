import Goldbach1745928.V7.Lichtman.DispersionWmAux9

/-!
# `LeafWmain` helpers X: summing the per-tuple bound over `(s₂, r₂)` and `(s₁, r₁)`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- The per-tuple bound of `wm_tuple_le` (with `v = V(ℓ)`, `E = Eₐ(ℓ)`, `t = τ(ℓ)τ(ρ₁)`). -/
def wmBt (κ v E t c₃ c₄ z : ℝ) (ℓ ρ₁ ρ₂ : ℕ) : ℝ :=
  κ * v / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) + κ * E / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) +
    κ * t / (((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) * ℓ) * (c₃ + c₄ * wmBad z ℓ ρ₁ ρ₂)

theorem wm_layerA {S R : ℝ} (hS : 1 / 2 ≤ S) (hR : 1 / 2 ≤ R) {z : ℝ} (hz : 0 < z)
    {κ v E t c₃ c₄ : ℝ} (hκ : 0 ≤ κ) (hv : 0 ≤ v) (hE : 0 ≤ E) (ht : 0 ≤ t) (hc₃ : 0 ≤ c₃)
    (hc₄ : 0 ≤ c₄) {ℓ ρ₁ : ℕ} (hℓ : 1 ≤ ℓ) (hρ₁ : 1 ≤ ρ₁) {W : ℝ}
    (hW : ((ℓ * ρ₁).primeFactors.card : ℝ) ≤ W) :
    ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, wmBt κ v E t c₃ c₄ z ℓ ρ₁ (s * r) ≤
      9 * (κ * v / ((ℓ * ρ₁ : ℕ) : ℝ)) + 9 * (κ * E / ((ℓ * ρ₁ : ℕ) : ℝ)) +
        κ * t / (((ℓ * ρ₁ : ℕ) : ℝ) * ℓ) * (9 * c₃ + c₄ * (16 * W / z)) := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hρ' : (0 : ℝ) < ρ₁ := by exact_mod_cast (show 0 < ρ₁ by omega)
  set k : ℝ := ((ℓ * ρ₁ : ℕ) : ℝ)
  have hk : 0 < k := by simp only [k]; push_cast; positivity
  set X₁ := κ * v / k + κ * E / k + κ * t / (k * ℓ) * c₃
  set X₂ := κ * t / (k * ℓ) * c₄
  have hpt : ∀ s ∈ dyadic S, ∀ r ∈ dyadic R, wmBt κ v E t c₃ c₄ z ℓ ρ₁ (s * r) =
      X₁ * ((1 : ℝ) / ((s * r : ℕ) : ℝ)) + X₂ * (wmBad z ℓ ρ₁ (s * r) / ((s * r : ℕ) : ℝ)) := by
    intro s hs r hr
    have hs0 : (0 : ℝ) < s := by exact_mod_cast wb_pos_of_mem_dyadic hs
    have hr0 : (0 : ℝ) < r := by exact_mod_cast wb_pos_of_mem_dyadic hr
    unfold wmBt
    simp only [X₁, X₂, k]
    push_cast
    field_simp
    ring
  rw [sum_congr rfl fun s hs => sum_congr rfl fun r hr => hpt s hs r hr]
  simp only [sum_add_distrib, ← mul_sum]
  have a1 := wm_sum_inv_sr_le hS hR
  have a2 := (wm_sum_bad_le hS hR hz ℓ ρ₁).trans
    (show 16 * ((ℓ * ρ₁).primeFactors.card : ℝ) / z ≤ 16 * W / z by gcongr)
  have hX₁ : 0 ≤ X₁ := by positivity
  have hX₂ : 0 ≤ X₂ := by positivity
  have := mul_le_mul_of_nonneg_left a1 hX₁
  have := mul_le_mul_of_nonneg_left a2 hX₂
  have e : 9 * (κ * v / k) + 9 * (κ * E / k) + κ * t / (k * ℓ) * (9 * c₃ + c₄ * (16 * W / z)) =
      X₁ * 9 + X₂ * (16 * W / z) := by simp only [X₁, X₂]; ring
  rw [e]; linarith

/-- The bound after the `(s₂, r₂)`-sum. -/
def wmBA (κ v E tℓ c : ℝ) (ℓ ρ₁ : ℕ) : ℝ :=
  9 * (κ * v / ((ℓ * ρ₁ : ℕ) : ℝ)) + 9 * (κ * E / ((ℓ * ρ₁ : ℕ) : ℝ)) +
    κ * (tℓ * (ρ₁.divisors.card : ℝ)) / (((ℓ * ρ₁ : ℕ) : ℝ) * ℓ) * c

theorem wm_layerB {S R : ℝ} (hS : 1 / 2 ≤ S) (hR : 1 / 2 ≤ R) {Λ : ℝ}
    (hΛS : ∑ n ∈ dyadic S, (n.divisors.card : ℝ) / n ≤ Λ)
    (hΛR : ∑ n ∈ dyadic R, (n.divisors.card : ℝ) / n ≤ Λ)
    {κ v E tℓ c : ℝ} (hκ : 0 ≤ κ) (hv : 0 ≤ v) (hE : 0 ≤ E) (ht : 0 ≤ tℓ) (hc : 0 ≤ c)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, wmBA κ v E tℓ c ℓ (s * r) ≤
      81 * (κ * v / ℓ) + 81 * (κ * E / ℓ) + κ * tℓ / ((ℓ : ℝ) * ℓ) * c * Λ ^ 2 := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hpt : ∀ s ∈ dyadic S, ∀ r ∈ dyadic R, wmBA κ v E tℓ c ℓ (s * r) ≤
      (9 * (κ * v / ℓ) + 9 * (κ * E / ℓ)) * ((1 : ℝ) / s * (1 / r)) +
        κ * tℓ / ((ℓ : ℝ) * ℓ) * c * (((s.divisors.card : ℝ) / s) * ((r.divisors.card : ℝ) / r)) := by
    intro s hs r hr
    have hs0 : (0 : ℝ) < s := by exact_mod_cast wb_pos_of_mem_dyadic hs
    have hr0 : (0 : ℝ) < r := by exact_mod_cast wb_pos_of_mem_dyadic hr
    have hτ : ((s * r).divisors.card : ℝ) ≤ (s.divisors.card : ℝ) * (r.divisors.card : ℝ) := by
      exact_mod_cast DivMoment.card_divisors_mul_le s r
    unfold wmBA
    have e1 : 9 * (κ * v / ((ℓ * (s * r) : ℕ) : ℝ)) + 9 * (κ * E / ((ℓ * (s * r) : ℕ) : ℝ)) =
        (9 * (κ * v / ℓ) + 9 * (κ * E / ℓ)) * ((1 : ℝ) / s * (1 / r)) := by
      push_cast; field_simp
    have e2 : κ * (tℓ * ((s * r).divisors.card : ℝ)) / (((ℓ * (s * r) : ℕ) : ℝ) * ℓ) * c =
        κ * tℓ / ((ℓ : ℝ) * ℓ) * c * ((1 / s * (1 / r)) * ((s * r).divisors.card : ℝ)) := by
      push_cast; field_simp
    have e3 : κ * tℓ / ((ℓ : ℝ) * ℓ) * c * (((s.divisors.card : ℝ) / s) *
        ((r.divisors.card : ℝ) / r)) = κ * tℓ / ((ℓ : ℝ) * ℓ) * c * ((1 / s * (1 / r)) *
          ((s.divisors.card : ℝ) * (r.divisors.card : ℝ))) := by field_simp
    rw [e1, e2, e3]
    gcongr
  refine (sum_le_sum fun s hs => sum_le_sum fun r hr => hpt s hs r hr).trans ?_
  rw [show ∑ s ∈ dyadic S, ∑ r ∈ dyadic R,
      ((9 * (κ * v / ℓ) + 9 * (κ * E / ℓ)) * ((1 : ℝ) / s * (1 / r)) +
        κ * tℓ / ((ℓ : ℝ) * ℓ) * c * (((s.divisors.card : ℝ) / s) * ((r.divisors.card : ℝ) / r))) =
      (9 * (κ * v / ℓ) + 9 * (κ * E / ℓ)) * ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, ((1 : ℝ) / s * (1 / r)) +
        κ * tℓ / ((ℓ : ℝ) * ℓ) * c * ∑ s ∈ dyadic S, ∑ r ∈ dyadic R,
          (((s.divisors.card : ℝ) / s) * ((r.divisors.card : ℝ) / r)) by
    simp only [sum_add_distrib, mul_sum]]
  have i1 := sum_dyadic_inv_le hS
  have i2 := sum_dyadic_inv_le hR
  have j : ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, (1 : ℝ) / s * (1 / r) ≤ 9 := by
    simp only [← mul_sum, ← sum_mul]
    have := sum_nonneg fun r (_ : r ∈ dyadic R) => (show (0 : ℝ) ≤ 1 / r by positivity)
    nlinarith [sum_nonneg fun s (_ : s ∈ dyadic S) => (show (0 : ℝ) ≤ 1 / s by positivity)]
  have j2 : ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, ((s.divisors.card : ℝ) / s) *
      ((r.divisors.card : ℝ) / r) ≤ Λ ^ 2 := by
    simp only [← mul_sum, ← sum_mul]
    have h0 := sum_nonneg fun r (_ : r ∈ dyadic R) =>
      (show (0 : ℝ) ≤ (r.divisors.card : ℝ) / r by positivity)
    have h1 := sum_nonneg fun s (_ : s ∈ dyadic S) =>
      (show (0 : ℝ) ≤ (s.divisors.card : ℝ) / s by positivity)
    nlinarith
  have hA : 0 ≤ 9 * (κ * v / ℓ) + 9 * (κ * E / ℓ) := by positivity
  have hB : 0 ≤ κ * tℓ / ((ℓ : ℝ) * ℓ) * c := by positivity
  have := mul_le_mul_of_nonneg_left j hA
  have := mul_le_mul_of_nonneg_left j2 hB
  nlinarith

end

end Goldbach1745928.V7.Lichtman
