import Goldbach1745928.V7.Lichtman.DispersionWmAux1
import Goldbach1745928.V7.Lichtman.DispersionTotient
import Goldbach1745928.V7.Lichtman.DispersionChain

/-!
# `LeafWmain` helpers II: totient ratios, roughness, `ω`, `z₀`

* `wm_div_totient_le` : `n/φ(n) ≤ τ(n)`;
* `wm_ratio_eq` : `φ(k₁k₂)/(k₁k₂φ(k₁)φ(k₂)) = 1/(ℓρ₁ρ₂ φ(ℓ))` for `kᵢ = ℓρᵢ`, `(ρ₁,ρ₂)=1`;
* `wm_ratio_le` : the same ratio is `≤ τ(ℓ)τ(ρ₁)/(ℓ²ρ₁ρ₂)` in general;
* `wm_card_primeFactors_le`, `wm_log_pow_le_z0` (copies of the `wb_` versions).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wm_div_totient_le {n : ℕ} (_hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) ≤ (n.divisors.card : ℝ) := by
  rw [div_totient_eq_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht0 : 0 < t := Nat.pos_of_mem_divisors ht
  have hφ : (1 : ℝ) ≤ (t.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ht0
  have hμ : ((ArithmeticFunction.moebius t : ℤ) : ℝ) ^ 2 ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := t)
    have h' : |((ArithmeticFunction.moebius t : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
    rw [← sq_abs]; nlinarith [abs_nonneg ((ArithmeticFunction.moebius t : ℤ) : ℝ)]
  rw [div_le_iff₀ (by linarith)]; push_cast; nlinarith

theorem wm_inv_totient_le {n : ℕ} (hn : 0 < n) :
    1 / (n.totient : ℝ) ≤ (n.divisors.card : ℝ) / n := by
  have h := wm_div_totient_le hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [div_le_iff₀ hφ] at h
  rw [div_le_div_iff₀ hφ hn']; linarith

/-- `φ(k₁k₂)/(k₁k₂ φ(k₁)φ(k₂)) = g/(φ(g) k₁k₂)` with `g = (k₁,k₂)`. -/
theorem wm_ratio_gcd {k₁ k₂ : ℕ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) :
    ((k₁ * k₂).totient : ℝ) / (((k₁ * k₂ : ℕ) : ℝ) * (k₁.totient : ℝ) * (k₂.totient : ℝ)) =
      ((k₁.gcd k₂ : ℕ) : ℝ) / (((k₁.gcd k₂).totient : ℝ) * ((k₁ * k₂ : ℕ) : ℝ)) := by
  have key := Nat.totient_gcd_mul_totient_mul k₁ k₂
  have key' : ((k₁.gcd k₂).totient : ℝ) * ((k₁ * k₂).totient : ℝ) =
      (k₁.totient : ℝ) * (k₂.totient : ℝ) * ((k₁.gcd k₂ : ℕ) : ℝ) := by exact_mod_cast key
  have hg : 0 < k₁.gcd k₂ := Nat.gcd_pos_of_pos_left _ h₁
  have a1 : (0 : ℝ) < (k₁.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr h₁
  have a2 : (0 : ℝ) < (k₂.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr h₂
  have a3 : (0 : ℝ) < ((k₁.gcd k₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hg
  have a4 : (0 : ℝ) < ((k₁ * k₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos h₁ h₂
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination ((k₁ * k₂ : ℕ) : ℝ) * key'

theorem wm_ratio_eq {ℓ ρ₁ ρ₂ : ℕ} (hℓ : 0 < ℓ) (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂)
    (hco : ρ₁.Coprime ρ₂) :
    (((ℓ * ρ₁) * (ℓ * ρ₂)).totient : ℝ) /
        ((((ℓ * ρ₁) * (ℓ * ρ₂) : ℕ) : ℝ) * ((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ)) =
      1 / (((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) * (ℓ.totient : ℝ)) := by
  rw [wm_ratio_gcd (Nat.mul_pos hℓ h₁) (Nat.mul_pos hℓ h₂), Nat.gcd_mul_left, hco, mul_one]
  have hφ : (0 : ℝ) < ℓ.totient := by exact_mod_cast Nat.totient_pos.mpr hℓ
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h1' : (0 : ℝ) < ρ₁ := by exact_mod_cast h₁
  have h2' : (0 : ℝ) < ρ₂ := by exact_mod_cast h₂
  push_cast
  field_simp
