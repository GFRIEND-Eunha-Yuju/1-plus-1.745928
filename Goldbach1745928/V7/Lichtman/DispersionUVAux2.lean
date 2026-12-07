import Goldbach1745928.V7.Lichtman.DispersionUVAux
import Goldbach1745928.V7.Lichtman.DispersionE1Outer
import Goldbach1745928.V7.Lichtman.DispersionE1Weil

/-!
# Helpers for the leaves `LeafU`, `LeafV`: per-tuple bounds

For one tuple with moduli `k₁ = ℓρ₁`, `k₂ = ℓρ₂`, given `1/φ(kᵢ) ≤ T` and divisor bounds `≤ D`:
* `U`: `|kInner - main| ≤ T² (4ND + 4N² Cu D)`;
* `V`: `|kInner - main| ≤ T (4ND + 4N² Cv D)`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

theorem copErr_exists : ∃ Cu : ℝ, 0 < Cu ∧ CopErr Cu :=
  scaledDyadicCutoff_finset_coprime_uniform_error

theorem progErr_exists : ∃ Cv : ℝ, 0 < Cv ∧ ProgErr Cv :=
  scaledDyadicCutoff_finset_coprime_progression_uniform_error

/-- Per-tuple bound for `U`. -/
theorem tupleU {Cu : ℝ} (hCu : CopErr Cu) (hCu0 : 0 ≤ Cu) {M N : ℝ} (hM : 0 < M)
    (hN : 1 ≤ N) (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) (a : ℤ) (ℓ ρ₁ ρ₂ : ℕ)
    (h1 : ℓ * ρ₁ ≠ 0) (h2 : ℓ * ρ₂ ≠ 0) {T D : ℝ}
    (hT1 : 1 / ((ℓ * ρ₁).totient : ℝ) ≤ T) (hT2 : 1 / ((ℓ * ρ₂).totient : ℝ) ≤ T)
    (hτ : ((ℓ * ρ₁ * (ℓ * ρ₂)).divisors.card : ℝ) ≤ D)
    (hτa : (a.natAbs.divisors.card : ℝ) ≤ D) :
    |kInner α N M (ΦU a) ℓ ρ₁ ρ₂ - mainT M (ℓ * ρ₁) (ℓ * ρ₂) *
        (aCop α N (ℓ * ρ₁) * aCop α N (ℓ * ρ₂))| ≤
      T * T * (4 * N * D + 4 * N ^ 2 * Cu * D) := by
  have hφ₁ : (0 : ℝ) < (ℓ * ρ₁).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h1)
  have hφ₂ : (0 : ℝ) < (ℓ * ρ₂).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h2)
  have hi₁ : 0 < 1 / ((ℓ * ρ₁).totient : ℝ) := by positivity
  have hi₂ : 0 < 1 / ((ℓ * ρ₂).totient : ℝ) := by positivity
  have hT0 : 0 ≤ T := hi₁.le.trans hT1
  rw [mainT_mul_aCop]
  refine (kInner_sub_le α hα (by linarith) M (ΦU a) ℓ ρ₁ ρ₂ (mainW M (ℓ * ρ₁) (ℓ * ρ₂))
    (b := 1 / (((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ)))
    (b' := Cu * ((ℓ * ρ₁ * (ℓ * ρ₂)).divisors.card : ℝ) /
      (((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ))) (by positivity) a
    (fun n₁ _ n₂ _ => pairU hCu hM a ℓ ρ₁ ρ₂ n₁ n₂ h1 h2)).trans ?_
  have hc := card_dyadic_le_two (show 1 / 2 ≤ N by linarith)
  have hb : 1 / (((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ)) ≤ T * T := by
    rw [← one_div_mul_one_div]; exact mul_le_mul hT1 hT2 hi₂.le hT0
  have hb' : Cu * ((ℓ * ρ₁ * (ℓ * ρ₂)).divisors.card : ℝ) /
      (((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ)) ≤ Cu * D * (T * T) := by
    calc _ = Cu * (((ℓ * ρ₁ * (ℓ * ρ₂)).divisors.card : ℝ) *
          (1 / (((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ)))) := by ring
      _ ≤ Cu * (D * (T * T)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hτ hb (by positivity) ((Nat.cast_nonneg _).trans hτ)) hCu0
      _ = _ := by ring
  have hD0 : 0 ≤ D := (Nat.cast_nonneg _).trans hτa
  calc _ ≤ T * T * (2 * (2 * N) * D) + ((2 * N) * (2 * N)) * (Cu * D * (T * T)) := by
        gcongr
    _ = _ := by ring

/-- Per-tuple bound for `V`. -/
theorem tupleV {Cv : ℝ} (hCv : ProgErr Cv) {M N : ℝ} (hM : 0 < M)
    (hN : 1 ≤ N) (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) (a : ℤ) (ℓ ρ₁ ρ₂ : ℕ)
    (h1 : ℓ * ρ₁ ≠ 0) (h2 : ℓ * ρ₂ ≠ 0) (hka : (ℓ * ρ₁).Coprime a.natAbs) {T D : ℝ}
    (hT2 : 1 / ((ℓ * ρ₂).totient : ℝ) ≤ T)
    (hτ : ((ℓ * ρ₂).divisors.card : ℝ) ≤ D)
    (hτa : (a.natAbs.divisors.card : ℝ) ≤ D) :
    |kInner α N M (ΦV a) ℓ ρ₁ ρ₂ - mainT M (ℓ * ρ₁) (ℓ * ρ₂) *
        (aCop α N (ℓ * ρ₁) * aCop α N (ℓ * ρ₂))| ≤
      T * (4 * N * D + 4 * N ^ 2 * Cv * D) := by
  have hφ₂ : (0 : ℝ) < (ℓ * ρ₂).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h2)
  have hi₂ : 0 < 1 / ((ℓ * ρ₂).totient : ℝ) := by positivity
  have hT0 : 0 ≤ T := hi₂.le.trans hT2
  have hCv0 := hCv.nonneg
  rw [mainT_mul_aCop]
  refine (kInner_sub_le α hα (by linarith) M (ΦV a) ℓ ρ₁ ρ₂ (mainW M (ℓ * ρ₁) (ℓ * ρ₂))
    (b := 1 / ((ℓ * ρ₂).totient : ℝ))
    (b' := Cv * ((ℓ * ρ₂).divisors.card : ℝ) / ((ℓ * ρ₂).totient : ℝ)) (by positivity) a
    (fun n₁ _ n₂ _ => pairV hCv hM a ℓ ρ₁ ρ₂ n₁ n₂ h1 h2 hka)).trans ?_
  have hc := card_dyadic_le_two (show 1 / 2 ≤ N by linarith)
  have hb' : Cv * ((ℓ * ρ₂).divisors.card : ℝ) / ((ℓ * ρ₂).totient : ℝ) ≤ Cv * D * T := by
    calc _ = Cv * (((ℓ * ρ₂).divisors.card : ℝ) * (1 / ((ℓ * ρ₂).totient : ℝ))) := by ring
      _ ≤ Cv * (D * T) := mul_le_mul_of_nonneg_left
          (mul_le_mul hτ hT2 hi₂.le ((Nat.cast_nonneg _).trans hτ)) hCv0
      _ = _ := by ring
  have hD0 : 0 ≤ D := (Nat.cast_nonneg _).trans hτa
  calc _ ≤ T * (2 * (2 * N) * D) + ((2 * N) * (2 * N)) * (Cv * D * T) := by
        gcongr
    _ = _ := by ring

end

end Goldbach1745928.V7.Lichtman
