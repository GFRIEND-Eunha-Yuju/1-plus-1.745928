import Goldbach1745928.V7.Lichtman.DispersionL46Cell

/-!
# Lemma 4.6, step 8: support facts (admissibility of the Fouvry pairs, `H < 1` for `S < 1`)
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real
open LiLiuPrereqFouvry.CoprimePartition

noncomputable section

open scoped Classical

/-- A rough `1 ≤ n ≤ x` has at most `(log log x)³` prime factors. -/
theorem card_primeFactors_le_loglog {x : ℝ} (hx : Real.exp 1 < x) {n : ℕ} (hn : 0 < n)
    (hnx : (n : ℝ) ≤ x) (hr : AllPrimeFactorsGt (z0 x) n) :
    n.primeFactors.card ≤ ⌊Real.log (Real.log x) ^ 3⌋₊ := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans hx
  have hl1 : 1 < Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
  have hll : 0 < Real.log (Real.log x) := Real.log_pos hl1
  have hL : 0 < Real.log (Real.log x) ^ 3 := by positivity
  have hz : 1 < z0 x := by
    unfold z0
    exact Real.one_lt_rpow (by linarith [Real.add_one_le_exp 1]) (by positivity)
  have hlz : Real.log (z0 x) = Real.log x / Real.log (Real.log x) ^ 3 := by
    unfold z0; rw [Real.log_rpow hx0]; ring
  have h1 := card_primeFactors_mul_log_le hz hn hr
  have h2 : Real.log n ≤ Real.log x := Real.log_le_log (by exact_mod_cast hn) hnx
  rw [hlz] at h1
  apply Nat.le_floor
  have : (n.primeFactors.card : ℝ) * Real.log x ≤ Real.log x * Real.log (Real.log x) ^ 3 := by
    have := h1.trans h2
    rw [mul_div_assoc', div_le_iff₀ hL] at this
    linarith
  nlinarith

/-- The Fouvry pairs of the support of `E₃` are admissible. -/
theorem admissible46 {x : ℝ} {a : ℤ} {α β γ : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ} {e f : ℕ}
    {N R S : ℝ} (hx : Real.exp 1 < x) (hcf : CoreCoeffs x a α β γ c c')
    (hN : 1 ≤ N) (hR : 1 / 2 ≤ R) (hS : 1 / 2 ≤ S) (hT : 8 * N * R * S ≤ x)
    (q s₁ r₁ s₂ r₂ n₁ n₂ : ℕ) (hs₂ : s₂ ∈ dyadic S) (hr₂ : r₂ ∈ dyadic R) (hn₁ : n₁ ∈ dyadic N)
    (hn₂ : n₂ ∈ dyadic N) (hz : c e s₁ * c' f r₁ * c e s₂ * c' f r₂ * (α n₁ * α n₂) ≠ 0)
    (hcop : n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂))) :
    (n₁ * r₂ * s₂, n₂) ∈ admissiblePairs ⌊8 * N * R * S⌋₊ ⌊Real.log (Real.log x) ^ 3⌋₊ := by
  have hz' := hz
  simp only [mul_ne_zero_iff] at hz'
  obtain ⟨⟨⟨⟨_, _⟩, hcs₂⟩, hcr₂⟩, hαn₁, hαn₂⟩ := hz'
  have m1 := (mem_dyadic (by linarith)).mp hs₂
  have m2 := (mem_dyadic (by linarith)).mp hr₂
  have m3 := (mem_dyadic (by linarith)).mp hn₁
  have m4 := (mem_dyadic (by linarith)).mp hn₂
  have p1 : 0 < s₂ := by exact_mod_cast (by linarith : (0 : ℝ) < S).trans m1.1
  have p2 : 0 < r₂ := by exact_mod_cast (by linarith : (0 : ℝ) < R).trans m2.1
  have p3 : 0 < n₁ := by exact_mod_cast (by linarith : (0 : ℝ) < N).trans m3.1
  have p4 : 0 < n₂ := by exact_mod_cast (by linarith : (0 : ℝ) < N).trans m4.1
  have hb1 : ((n₁ * r₂ * s₂ : ℕ) : ℝ) ≤ 8 * N * R * S := by
    push_cast
    have a1 : (n₁ : ℝ) * r₂ ≤ (2 * N) * (2 * R) :=
      mul_le_mul m3.2 m2.2 (Nat.cast_nonneg _) (by linarith)
    have a2 : (n₁ : ℝ) * r₂ * s₂ ≤ (2 * N) * (2 * R) * (2 * S) :=
      mul_le_mul a1 m1.2 (Nat.cast_nonneg _) (by positivity)
    linarith
  have hb2 : (n₂ : ℝ) ≤ 8 * N * R * S := by
    have h4 : 1 / 4 ≤ R * S := by nlinarith
    have : 2 * N ≤ 8 * N * R * S := by nlinarith
    linarith [m4.2]
  have hr1 : AllPrimeFactorsGt (z0 x) (n₁ * r₂ * s₂) :=
    rough_mul (rough_mul (hcf.hαr n₁ hαn₁) (hcf.hc'r f r₂ hcr₂).1) (hcf.hcs e s₂ hcs₂).1
  rw [mem_admissiblePairs]
  refine ⟨⟨Nat.mul_pos (Nat.mul_pos p3 p2) p1, Nat.le_floor hb1⟩, ⟨p4, Nat.le_floor hb2⟩, ?_, ?_, ?_⟩
  · have h' : n₁ * r₂ * s₂ ∣ n₁ * q * (e * f) * (s₂ * r₂) := ⟨q * (e * f), by ring⟩
    exact (Nat.Coprime.coprime_dvd_right h' hcop).symm
  · exact card_primeFactors_le_loglog hx (by positivity) (hb1.trans hT) hr1
  · exact card_primeFactors_le_loglog hx p4 (hb2.trans hT) (hcf.hαr n₂ hαn₂)

/-- For `S < 1` the truncation `H₂` is `< 1`. -/
theorem dispH2_lt_one {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hsc : CoreScales ε c₀ x N M Q E F S R a)
    (hx : 1 ≤ x) (hS : S < 1) (hbig : 128 * c₀ < x ^ (17 * ε / 2 - ε / 500)) (hε : 0 < ε) :
    dispH2 ε x M Q E F S R < 1 := by
  have hx0 : 0 < x := by linarith
  have hN0 : 0 < N := by linarith [hsc.hN]
  have hM0 : 0 < M := by linarith [hsc.hM]
  have hQ0 : 0 < Q := by linarith [hsc.hQ]
  have hS0 : 0 < S := by linarith [hsc.hS]
  have hR0 : 0 < R := by linarith [hsc.hR]
  have hE0 : 0 < E := by linarith [hsc.hE]
  have hF0 : 0 < F := by linarith [hsc.hF]
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have hc0 : 0 < c₀ := by
    have := hsc.hx₁; by_contra h; push Not at h
    nlinarith [mul_pos hN0 hM0]
  -- Q E F S²R²/M ≤ x^{ε/1000} · c₀ · x^{-17ε/2}
  have h1 : Q * (S * R) ^ 2 / M < c₀ * x ^ (1 - 15 * ε / 2) / (x * x ^ ε) := by
    have hQN := hsc.hQN
    rw [lt_div_iff₀ hxe] at hQN
    have hxNM := hsc.hx₁
    have h51 := hsc.h51a
    rw [div_lt_div_iff₀ hM0 (by positivity)]
    have hS2 : (S * R) ^ 2 ≤ R ^ 2 * S := by
      have : S * S ≤ S := by nlinarith
      nlinarith [sq_nonneg R]
    calc Q * (S * R) ^ 2 * (x * x ^ ε) ≤ Q * (R ^ 2 * S) * (x * x ^ ε) := by gcongr
      _ = Q * x ^ ε * (R ^ 2 * S) * x := by ring
      _ < N * (R ^ 2 * S) * x := by
          have : 0 < R ^ 2 * S * x := by positivity
          nlinarith
      _ ≤ N * (R ^ 2 * S) * (c₀ * (N * M)) := by gcongr
      _ = c₀ * (N ^ 2 * R ^ 2 * S) * M := by ring
      _ < c₀ * x ^ (1 - 15 * ε / 2) * M := by gcongr
  have e2 : c₀ * x ^ (1 - 15 * ε / 2) / (x * x ^ ε) = c₀ * x ^ (-(17 * ε / 2)) := by
    have h1 : x ^ (1 - 15 * ε / 2) = x ^ (-(17 * ε / 2)) * (x * x ^ ε) := by
      rw [← Real.rpow_one_add' hx0.le (by linarith), ← Real.rpow_add hx0]; ring_nf
    rw [h1]; field_simp
  rw [e2] at h1
  have hEF := hsc.hEF
  unfold dispH2
  have step : 128 * x ^ (ε / 1000) * Q * E * F * (S * R) ^ 2 / M =
      128 * x ^ (ε / 1000) * (E * F) * (Q * (S * R) ^ 2 / M) := by ring
  rw [step]
  have hxe1 : 0 < x ^ (ε / 1000) := Real.rpow_pos_of_pos hx0 _
  calc 128 * x ^ (ε / 1000) * (E * F) * (Q * (S * R) ^ 2 / M)
      ≤ 128 * x ^ (ε / 1000) * x ^ (ε / 1000) * (Q * (S * R) ^ 2 / M) := by gcongr
    _ ≤ 128 * x ^ (ε / 1000) * x ^ (ε / 1000) * (c₀ * x ^ (-(17 * ε / 2))) := by
        gcongr
    _ = 128 * c₀ * x ^ (-(17 * ε / 2 - ε / 500)) := by
        have : x ^ (ε / 1000) * x ^ (ε / 1000) * x ^ (-(17 * ε / 2)) =
            x ^ (-(17 * ε / 2 - ε / 500)) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
        rw [← this]; ring
    _ < 1 := by
        rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
        exact hbig

end

end Goldbach1745928.V7.Lichtman
