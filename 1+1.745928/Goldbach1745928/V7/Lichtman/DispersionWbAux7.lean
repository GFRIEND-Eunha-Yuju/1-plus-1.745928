import Goldbach1745928.V7.Lichtman.DispersionWbAux6

/-! # Aux for `LeafWbad`: the combined bound for `|kSum ΦWB|` -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wb_sumG_eq (z N Cl x : ℝ) (a : ℤ) (T₀ : ℝ) (A B C Mr Nr : Finset ℕ) :
    ∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, ∑ m ∈ Mr, ∑ n₁ ∈ Nr, ∑ n₂ ∈ Nr,
        wbGT z N Cl x a T₀ (q * (e * f)) m n₁ n₂ =
      T₀ ^ 4 * (∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, ∑ m ∈ Mr, ∑ n₁ ∈ Nr, ∑ n₂ ∈ Nr,
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ ∧
          wbBad z N Cl x a (q * (e * f)) m n₁ n₂ then (1 : ℝ) else 0)) +
      (∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, ∑ m ∈ Mr, ∑ n₁ ∈ Nr, ∑ n₂ ∈ Nr,
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ then wbD a m n₁ ^ 6 else 0)) /
          T₀ ^ 2 +
      (∑ q ∈ A, ∑ e ∈ B, ∑ f ∈ C, ∑ m ∈ Mr, ∑ n₁ ∈ Nr, ∑ n₂ ∈ Nr,
        (if wbA a (q * (e * f)) m n₁ ∧ wbA a (q * (e * f)) m n₂ then wbD a m n₂ ^ 6 else 0)) /
          T₀ ^ 2 := by
  simp only [wbG_le, sum_add_distrib, Finset.mul_sum, Finset.sum_div]

/-- `|kSum ΦWB| ≤ T₀⁴·(part I bound) + 2 (V + 1) S₉ / T₀²`. -/
theorem wb_kSum_le {x T₀ : ℝ} (hT : 0 < T₀) {a : ℤ} {α β γ : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ}
    (hcc : CoreCoeffs x a α β γ c c') {N M Q E F S R Cl : ℝ} (hN : 1 ≤ N) (hM : 0 ≤ M)
    (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E) (hF : 1 / 2 ≤ F) (hz : 0 < z0 x)
    (hh : 0 ≤ N / Real.log x ^ Cl) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ ℓ m n₁ : ℕ, m ∈ mRange M → n₁ ∈ dyadic N → wbA a ℓ m n₁ →
      (n₁.primeFactors.card : ℝ) ≤ W ∧ ((wbX a m n₁).natAbs.primeFactors.card : ℝ) ≤ W) :
    |kSum α c c' a N M Q E F S R (ΦWB a N Cl x)| ≤
      T₀ ^ 4 * ((2 * Q) * ((2 * E) * ((2 * F) * ((3 * M) *
        ((N / (Q * E * F) + 1) * ((1 + 2 * (N / Real.log x ^ Cl) / (Q * E * F)) +
          2 * W * (N / (Q * E * F * z0 x) + 1))))))) +
      2 * ((N / (Q * E * F) + 1) * ∑ m ∈ mRange M, ∑ n ∈ dyadic N,
        (if ((m * n : ℕ) : ℤ) = a then (0 : ℝ)
          else ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 9)) / T₀ ^ 2 := by
  refine (wb_reduce hT hcc N M Q E F S R Cl).trans ?_
  rw [wb_sumG_eq]
  have h1 := wb_partI hN hM hQ hE hF a hz Cl x hh hW0 hW
  have h2 := wb_partII (M := M) hN hQ hE hF a
  have h3 := wb_partII' (M := M) hN hQ hE hF a
  have hT2 : 0 < T₀ ^ 2 := by positivity
  have hT4 : 0 < T₀ ^ 4 := by positivity
  have e1 := mul_le_mul_of_nonneg_left h1 hT4.le
  have e2 := div_le_div_of_nonneg_right h2 hT2.le
  have e3 := div_le_div_of_nonneg_right h3 hT2.le
  have : 2 * ((N / (Q * E * F) + 1) * ∑ m ∈ mRange M, ∑ n ∈ dyadic N,
        (if ((m * n : ℕ) : ℤ) = a then (0 : ℝ)
          else ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 9)) / T₀ ^ 2 =
      ((N / (Q * E * F) + 1) * ∑ m ∈ mRange M, ∑ n ∈ dyadic N,
        (if ((m * n : ℕ) : ℤ) = a then (0 : ℝ)
          else ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 9)) / T₀ ^ 2 +
      ((N / (Q * E * F) + 1) * ∑ m ∈ mRange M, ∑ n ∈ dyadic N,
        (if ((m * n : ℕ) : ℤ) = a then (0 : ℝ)
          else ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 9)) / T₀ ^ 2 := by ring
  linarith

/-- Final real algebra of `LeafWbad`. -/
theorem algWb {x N M Q E F LC Lp T W z c₀ C₉ Λ S9 : ℝ} (_hx : 0 < x) (hN : 1 ≤ N)
    (hM : 1 ≤ M) (hQ : 0 < Q) (hE : 0 < E) (hF : 0 < F) (hLC : 0 < LC) (hLp : 0 < Lp)
    (hT : 0 < T) (hW : 0 ≤ W) (hz : 0 < z) (hc₀ : 0 < c₀) (hC₉ : 0 ≤ C₉) (hΛ : 0 ≤ Λ)
    (hY : M * N ≤ c₀ * x) (hV : 1 ≤ N / (Q * E * F)) (hS9 : S9 ≤ C₉ * (M * N) * Λ)
    (h1 : 48 * T ^ 4 * (1 + 2 * W) * c₀ ^ 2 * Lp ≤ N / (Q * E * F))
    (h2 : 48 * T ^ 4 * (2 / LC + 2 * W / z) * c₀ ^ 2 * Lp ≤ 1)
    (h3 : 4 * C₉ * Λ * c₀ ^ 2 * Lp ≤ T ^ 2) :
    T ^ 4 * ((2 * Q) * ((2 * E) * ((2 * F) * ((3 * M) *
        ((N / (Q * E * F) + 1) * ((1 + 2 * (N / LC) / (Q * E * F)) +
          2 * W * (N / (Q * E * F * z) + 1))))))) +
      2 * ((N / (Q * E * F) + 1) * S9) / T ^ 2 ≤
      3 * x ^ 2 / (Q * E * F * M * Lp) := by
  set P := Q * E * F with hPdef
  have hP : 0 < P := by positivity
  set V := N / P with hVdef
  have hNV : N = V * P := by rw [hVdef]; field_simp
  set Y := M * N with hYdef
  have hY0 : 0 < Y := by positivity
  have hB : Y * V / (c₀ ^ 2 * Lp) ≤ x ^ 2 / (P * M * Lp) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hY2 : Y ^ 2 ≤ (c₀ * x) ^ 2 := pow_le_pow_left₀ hY0.le hY 2
    have e : Y * V * (P * M * Lp) = Y ^ 2 * Lp := by rw [hYdef, hNV]; ring
    rw [e]
    have : (c₀ * x) ^ 2 * Lp = x ^ 2 * (c₀ ^ 2 * Lp) := by ring
    nlinarith
  have hT1 : T ^ 4 * ((2 * Q) * ((2 * E) * ((2 * F) * ((3 * M) *
        ((V + 1) * ((1 + 2 * (N / LC) / P) + 2 * W * (N / (P * z) + 1))))))) =
      24 * T ^ 4 * (P * M) * (V + 1) * ((1 + 2 * W) + V * (2 / LC + 2 * W / z)) := by
    rw [hNV, hPdef]; field_simp; ring
  rw [hT1]
  have hPMV : P * M * V = Y := by rw [hYdef, hNV]; ring
  have hV1 : V + 1 ≤ 2 * V := by linarith
  have hk : 0 ≤ (1 + 2 * W) + V * (2 / LC + 2 * W / z) := by positivity
  have t1 : 24 * T ^ 4 * (P * M) * (V + 1) * ((1 + 2 * W) + V * (2 / LC + 2 * W / z)) ≤
      48 * T ^ 4 * (1 + 2 * W) * Y + 48 * T ^ 4 * (2 / LC + 2 * W / z) * Y * V := by
    have := mul_le_mul_of_nonneg_left hV1
      (show 0 ≤ 24 * T ^ 4 * (P * M) * ((1 + 2 * W) + V * (2 / LC + 2 * W / z)) by positivity)
    have e : 24 * T ^ 4 * (P * M) * ((1 + 2 * W) + V * (2 / LC + 2 * W / z)) * (2 * V) =
        48 * T ^ 4 * (1 + 2 * W) * (P * M * V) +
          48 * T ^ 4 * (2 / LC + 2 * W / z) * (P * M * V) * V := by ring
    rw [hPMV] at e
    calc 24 * T ^ 4 * (P * M) * (V + 1) * ((1 + 2 * W) + V * (2 / LC + 2 * W / z)) =
        24 * T ^ 4 * (P * M) * ((1 + 2 * W) + V * (2 / LC + 2 * W / z)) * (V + 1) := by ring
      _ ≤ _ := this
      _ = _ := e
  have hc2 : 0 < c₀ ^ 2 * Lp := by positivity
  have u1 : 48 * T ^ 4 * (1 + 2 * W) * Y ≤ Y * V / (c₀ ^ 2 * Lp) := by
    rw [le_div_iff₀ hc2]
    have := mul_le_mul_of_nonneg_left h1 hY0.le
    calc 48 * T ^ 4 * (1 + 2 * W) * Y * (c₀ ^ 2 * Lp) =
        Y * (48 * T ^ 4 * (1 + 2 * W) * c₀ ^ 2 * Lp) := by ring
      _ ≤ Y * V := this
  have u2 : 48 * T ^ 4 * (2 / LC + 2 * W / z) * Y * V ≤ Y * V / (c₀ ^ 2 * Lp) := by
    rw [le_div_iff₀ hc2]
    have hYV : 0 ≤ Y * V := by positivity
    have := mul_le_mul_of_nonneg_left h2 hYV
    calc 48 * T ^ 4 * (2 / LC + 2 * W / z) * Y * V * (c₀ ^ 2 * Lp) =
        Y * V * (48 * T ^ 4 * (2 / LC + 2 * W / z) * c₀ ^ 2 * Lp) := by ring
      _ ≤ Y * V * 1 := this
      _ = Y * V := mul_one _
  have u3 : 2 * ((V + 1) * S9) / T ^ 2 ≤ Y * V / (c₀ ^ 2 * Lp) := by
    have hT2 : 0 < T ^ 2 := by positivity
    rw [div_le_div_iff₀ hT2 hc2]
    have hS0 : (V + 1) * S9 ≤ (2 * V) * (C₉ * Y * Λ) := by
      by_cases hs : 0 ≤ S9
      · exact mul_le_mul hV1 hS9 hs (by positivity)
      · push Not at hs
        have : (V + 1) * S9 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.le
        have : 0 ≤ (2 * V) * (C₉ * Y * Λ) := by positivity
        linarith
    have hYV : 0 ≤ Y * V := by positivity
    have := mul_le_mul_of_nonneg_left h3 hYV
    have e1 : 2 * ((2 * V) * (C₉ * Y * Λ)) * (c₀ ^ 2 * Lp) = Y * V * (4 * C₉ * Λ * c₀ ^ 2 * Lp) :=
      by ring
    have : 2 * ((V + 1) * S9) * (c₀ ^ 2 * Lp) ≤ 2 * ((2 * V) * (C₉ * Y * Λ)) * (c₀ ^ 2 * Lp) :=
      mul_le_mul_of_nonneg_right (by linarith) hc2.le
    calc 2 * ((V + 1) * S9) * (c₀ ^ 2 * Lp) ≤ 2 * ((2 * V) * (C₉ * Y * Λ)) * (c₀ ^ 2 * Lp) :=
        this
      _ = Y * V * (4 * C₉ * Λ * c₀ ^ 2 * Lp) := e1
      _ ≤ Y * V * T ^ 2 := by assumption
  have hfin : 3 * x ^ 2 / (P * M * Lp) = 3 * (x ^ 2 / (P * M * Lp)) := by ring
  rw [show Q * E * F * M * Lp = P * M * Lp by rw [hPdef]] at *
  linarith

-- PLACEHOLDER_WB7

end

end Goldbach1745928.V7.Lichtman
