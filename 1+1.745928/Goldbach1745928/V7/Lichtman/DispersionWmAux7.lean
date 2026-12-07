import Goldbach1745928.V7.Lichtman.DispersionWmAux6

/-!
# `LeafWmain` helpers VII: the per-tuple bound `wm_tuple_le`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wm_tuple_le (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) {z : ℝ} (hz : 0 < z)
    (hαr : ∀ n, α n ≠ 0 → AllPrimeFactorsGt z n) {N : ℝ} (hN : 0 ≤ N) (a : ℤ) (Cl x : ℝ)
    {ℓ ρ₁ ρ₂ : ℕ} (hℓ : 1 ≤ ℓ) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hr₁ : AllPrimeFactorsGt z ρ₁) (hr₂ : AllPrimeFactorsGt z ρ₂)
    (ha₁ : ρ₁.Coprime a.natAbs) (ha₂ : ρ₂.Coprime a.natAbs)
    (hh : 0 ≤ N / Real.log x ^ Cl) {W : ℝ}
    (hWn : ∀ n ∈ dyadic N, (n.primeFactors.card : ℝ) ≤ W)
    (hW₁ : (ρ₁.primeFactors.card : ℝ) ≤ W) (hW₂ : (ρ₂.primeFactors.card : ℝ) ≤ W)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    |(∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
        (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then κ / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) else 0)) -
      κ * (((ℓ * ρ₁) * (ℓ * ρ₂)).totient : ℝ) /
        ((((ℓ * ρ₁) * (ℓ * ρ₂) : ℕ) : ℝ) * ((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ)) *
        (aCop α N (ℓ * ρ₁) * aCop α N (ℓ * ρ₂))| ≤
      κ * wmV α N ℓ / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) +
      κ * wmEa N (N / Real.log x ^ Cl) z W ℓ / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) +
      κ * ((ℓ.divisors.card : ℝ) * (ρ₁.divisors.card : ℝ)) / (((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) * ℓ) *
        (16 * W * (N + 1) * N / z + 4 * (N + 1) ^ 2 * wmBad z ℓ ρ₁ ρ₂) := by
  set D : ℝ := ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ)
  have hℓ0 : 0 < ℓ := by omega
  have hD : 0 < D := by
    have : 0 < ℓ * ρ₁ * ρ₂ := by positivity
    exact Nat.cast_pos.mpr this
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set τ : ℝ := (ℓ.divisors.card : ℝ) * (ρ₁.divisors.card : ℝ)
  have hτ1 : (1 : ℝ) ≤ (ρ₁.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hρ₁⟩
  have hτℓ : (1 : ℝ) ≤ (ℓ.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  set r := (((ℓ * ρ₁) * (ℓ * ρ₂)).totient : ℝ) /
        ((((ℓ * ρ₁) * (ℓ * ρ₂) : ℕ) : ℝ) * ((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ))
  have hr0 : 0 ≤ r := by positivity
  have hrle : r ≤ τ / (D * ℓ) :=
    wm_ratio_le_tau hℓ0 (Nat.pos_of_ne_zero hρ₁) (Nat.pos_of_ne_zero hρ₂)
  set G := ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
        (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then (1 : ℝ) else 0)
  have hY : (∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, α n₁ * α n₂ *
        (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then κ / D else 0)) = κ / D * G := by
    rw [mul_sum]; refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun n₂ _ => ?_
    split_ifs <;> ring
  have hX : κ * (((ℓ * ρ₁) * (ℓ * ρ₂)).totient : ℝ) /
        ((((ℓ * ρ₁) * (ℓ * ρ₂) : ℕ) : ℝ) * ((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ)) =
      κ * r := by rw [mul_div_assoc]
  rw [hY, hX]
  set A₁ := aCop α N (ℓ * ρ₁)
  set A₂ := aCop α N (ℓ * ρ₂)
  have hA₁ := wm_abs_aCop_le α hα hN (ℓ * ρ₁)
  have hA₂ := wm_abs_aCop_le α hα hN (ℓ * ρ₂)
  have hV0 := wm_V_nonneg α N ℓ
  have hW0 : 0 ≤ W := (Nat.cast_nonneg _).trans hW₁
  have hEa : 0 ≤ wmEa N (N / Real.log x ^ Cl) z W ℓ := by unfold wmEa; positivity
  have hB0 := wmBad_nonneg z ℓ ρ₁ ρ₂
  have hτ0 : 0 ≤ τ := by positivity
  have t1 : 0 ≤ κ * wmV α N ℓ / D := by positivity
  have t2 : 0 ≤ κ * wmEa N (N / Real.log x ^ Cl) z W ℓ / D := by positivity
  have hκτ : 0 ≤ κ * τ / (D * ℓ) := by positivity
  by_cases htc : ρ₁.Coprime (a.natAbs * ρ₂) ∧ ρ₂.Coprime (a.natAbs * ℓ * ρ₁)
  · -- generic tuple
    have hco : ρ₁.Coprime ρ₂ := (Nat.coprime_mul_iff_right.mp htc.1).2
    have hreq : r = 1 / (D * (ℓ.totient : ℝ)) :=
      wm_ratio_eq hℓ0 (Nat.pos_of_ne_zero hρ₁) (Nat.pos_of_ne_zero hρ₂) hco
    have hφ : (0 : ℝ) < ℓ.totient := by exact_mod_cast Nat.totient_pos.mpr hℓ0
    have hφinv : 1 / (ℓ.totient : ℝ) ≤ τ / ℓ := by
      refine (wm_inv_totient_le hℓ0).trans ?_
      gcongr; nlinarith
    set A := aCop α N ℓ
    have hZ : wmZ α N ℓ = wmV α N ℓ + A ^ 2 / (ℓ.totient : ℝ) := by
      rw [wm_V_eq α N hℓ0, wmA_eq_aCop]; ring
    have hGZ := wm_YZ_le α hα hz hαr hN a Cl x hℓ hρ₁ hρ₂ hr₁ hr₂ htc hh hWn hW₁ hW₂
    have hA := wm_abs_aCop_le α hα hN ℓ
    have d₁ := wm_aCop_sub_le α hα hN ℓ hρ₁ hz hr₁
    have d₂ := wm_aCop_sub_le α hα hN ℓ hρ₂ hz hr₂
    have hq : 0 ≤ 4 * N / z := by positivity
    have hAA : |A ^ 2 - A₁ * A₂| ≤ 8 * W * (N + 1) * N / z := by
      have e : A ^ 2 - A₁ * A₂ = A * (A - A₂) + A₂ * (A - A₁) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have u1 : |A - A₂| ≤ W * (4 * N / z) := d₂.trans (mul_le_mul_of_nonneg_right hW₂ hq)
      have u2 : |A - A₁| ≤ W * (4 * N / z) := d₁.trans (mul_le_mul_of_nonneg_right hW₁ hq)
      have := mul_le_mul hA u1 (abs_nonneg _) (by linarith)
      have := mul_le_mul hA₂ u2 (abs_nonneg _) (by linarith)
      have e2 : 8 * W * (N + 1) * N / z = 2 * ((N + 1) * (W * (4 * N / z))) := by ring
      rw [e2]; linarith
    have key : κ / D * G - κ * r * (A₁ * A₂) = κ / D * (G - wmZ α N ℓ) +
        κ * wmV α N ℓ / D + κ / D * (1 / (ℓ.totient : ℝ)) * (A ^ 2 - A₁ * A₂) := by
      rw [hreq, hZ]; field_simp; ring
    rw [key]
    have b1 : |κ / D * (G - wmZ α N ℓ)| ≤ κ / D * wmEa N (N / Real.log x ^ Cl) z W ℓ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hGZ (by positivity)
    have b3 : |κ / D * (1 / (ℓ.totient : ℝ)) * (A ^ 2 - A₁ * A₂)| ≤
        κ * τ / (D * ℓ) * (8 * W * (N + 1) * N / z) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have : κ / D * (1 / (ℓ.totient : ℝ)) ≤ κ * τ / (D * ℓ) := by
        have := mul_le_mul_of_nonneg_left hφinv (show 0 ≤ κ / D by positivity)
        calc κ / D * (1 / (ℓ.totient : ℝ)) ≤ κ / D * (τ / ℓ) := this
          _ = κ * τ / (D * ℓ) := by field_simp
      exact mul_le_mul this hAA (abs_nonneg _) hκτ
    have b4 := abs_add_le (κ / D * (G - wmZ α N ℓ) + κ * wmV α N ℓ / D)
      (κ / D * (1 / (ℓ.totient : ℝ)) * (A ^ 2 - A₁ * A₂))
    have b5 := abs_add_le (κ / D * (G - wmZ α N ℓ)) (κ * wmV α N ℓ / D)
    rw [abs_of_nonneg t1] at b5
    have e1 : κ / D * wmEa N (N / Real.log x ^ Cl) z W ℓ =
        κ * wmEa N (N / Real.log x ^ Cl) z W ℓ / D := by ring
    have : κ * τ / (D * ℓ) * (8 * W * (N + 1) * N / z) ≤ κ * τ / (D * ℓ) *
        (16 * W * (N + 1) * N / z + 4 * (N + 1) ^ 2 * wmBad z ℓ ρ₁ ρ₂) := by
      apply mul_le_mul_of_nonneg_left _ hκτ
      have : 0 ≤ 8 * W * (N + 1) * N / z := by positivity
      have : 0 ≤ 4 * (N + 1) ^ 2 * wmBad z ℓ ρ₁ ρ₂ := by positivity
      have : 16 * W * (N + 1) * N / z = 2 * (8 * W * (N + 1) * N / z) := by ring
      linarith
    linarith
  · -- non-generic tuple
    have hG : G = 0 := sum_eq_zero fun n₁ _ => sum_eq_zero fun n₂ _ => by
      rw [if_neg (fun hk => htc ⟨hk.1, hk.2.1⟩), mul_zero]
    rw [hG, mul_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_mul]
    have hb := wm_one_le_bad hℓ hρ₁ hr₂ ha₁ ha₂ htc
    have h1 : κ * r ≤ κ * τ / (D * ℓ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrle hκ
    have h2 : |A₁| * |A₂| ≤ 4 * (N + 1) ^ 2 * wmBad z ℓ ρ₁ ρ₂ := by
      have := mul_le_mul hA₁ hA₂ (abs_nonneg _) (by linarith)
      nlinarith
    have h3 := mul_le_mul h1 h2 (by positivity) hκτ
    have : 0 ≤ κ * τ / (D * ℓ) * (16 * W * (N + 1) * N / z) := by positivity
    rw [abs_of_nonneg hr0, mul_add]; linarith

end

end Goldbach1745928.V7.Lichtman
