import Goldbach1745928.V7.Lichtman.Lemma51Core
import Goldbach1745928.V7.Lichtman.Lemma51SmoothDiv
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTauPointwise
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean

/-!
# Lemma 5.1: arithmetic constants (divisor bound, smooth divisors, logarithm) in `u = x^{η}`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

/-- `τ(m) ≤ A₁ x^{3η}` for `m ≤ 100x`. -/
theorem tau_const {η : ℝ} (hη : 0 < η) (_hη1 : η ≤ 1) :
    ∃ A1 : ℝ, 0 ≤ A1 ∧ ∀ x : ℝ, 1 ≤ x → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 100 * x →
      (m.divisors.card : ℝ) ≤ A1 * (x ^ η) ^ 3 := by
  obtain ⟨C, hC, hb⟩ := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.fouvryTau_le_const_rpow
    (k := 2) (by norm_num) (ε := 3 * η) (by positivity)
  refine ⟨C * 100 ^ (3 * η), by positivity, fun x hx m hm hmx => ?_⟩
  have h := hb m hm
  rw [MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.fouvryTau_two] at h
  refine h.trans ?_
  have hm0 : (0 : ℝ) ≤ m := by positivity
  calc C * (m : ℝ) ^ (3 * η) ≤ C * (100 * x) ^ (3 * η) := by gcongr
    _ = C * 100 ^ (3 * η) * (x ^ η) ^ 3 := by
        rw [Real.mul_rpow (by norm_num) (by linarith), ← Real.rpow_natCast (x ^ η) 3,
          ← Real.rpow_mul (by linarith)]
        push_cast; ring_nf

/-- `#{n'' ≤ M' : n'' ∣ a^∞} ≤ A₂ x^{4η}` when `|a| M' ≤ 10 x⁴`. -/
theorem nsd_const {η : ℝ} (hη : 0 < η) :
    ∃ A2 : ℝ, 0 ≤ A2 ∧ ∀ x : ℝ, 1 ≤ x → ∀ a : ℤ, a ≠ 0 → ∀ M' : ℝ, 1 ≤ M' →
      |(a : ℝ)| * M' ≤ 10 * x ^ 4 →
      ((smoothDivisors a M').card : ℝ) ≤ A2 * (x ^ η) ^ 4 := by
  obtain ⟨C, hC, hb⟩ := card_smoothDivisors_le hη
  refine ⟨C * 10 ^ η, by positivity, fun x hx a ha M' hM' hAM => ?_⟩
  refine (hb a ha M' hM').trans ?_
  have h0 : 0 ≤ |(a : ℝ)| * M' := by positivity
  calc C * (|(a : ℝ)| * M') ^ η ≤ C * (10 * x ^ 4) ^ η := by gcongr
    _ = C * 10 ^ η * (x ^ η) ^ 4 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast x 4,
          ← Real.rpow_mul (by linarith), ← Real.rpow_natCast (x ^ η) 4,
          ← Real.rpow_mul (by linarith)]
        push_cast; ring_nf

/-- `3 + 2 log(⌊2S⌋+1) ≤ K_l x^η` when `S ≤ x`. -/
theorem log_const {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ Kl : ℝ, 0 ≤ Kl ∧ ∀ x : ℝ, 1 ≤ x → ∀ S : ℝ, 1 ≤ S → S ≤ x →
      3 + 2 * Real.log ((⌊2 * S⌋₊ + 1 : ℕ) : ℝ) ≤ Kl * x ^ η := by
  refine ⟨3 + 6 / η, by positivity, fun x hx S hS hSx => ?_⟩
  have hu : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  have h1 : (((⌊2 * S⌋₊ + 1 : ℕ) : ℝ)) ≤ 3 * x := by
    push_cast
    have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * S)
    linarith
  have hpos : (0 : ℝ) < ((⌊2 * S⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have h2 : Real.log ((⌊2 * S⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (3 * x) :=
    Real.log_le_log hpos h1
  have h3 : Real.log (3 * x) ≤ (3 * x) ^ η / η := Real.log_le_rpow_div (by positivity) hη
  have h4 : (3 * x) ^ η ≤ 3 * x ^ η := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    gcongr
    calc (3 : ℝ) ^ η ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1
      _ = 3 := by norm_num
  have h5 : (3 * x) ^ η / η ≤ 3 * x ^ η / η := div_le_div_of_nonneg_right h4 hη.le
  have e : (3 + 6 / η) * x ^ η = 3 * x ^ η + 2 * (3 * x ^ η / η) := by ring
  rw [e]
  linarith

end

end Goldbach1745928.V7.Lichtman
