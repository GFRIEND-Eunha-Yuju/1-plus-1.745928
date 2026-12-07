import Goldbach1745928.V7.Lichtman.DispersionPhase
import Goldbach1745928.V7.Lichtman.DispersionChain
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTauPointwise
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryZeroModeBound

/-!
# Lemma 4.7 (Weil route): rearrangement of `E₁` and counting lemmas
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

/-- `E₁` with the `q`-sum innermost. -/
theorem dispE1_eq_qSum (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R H : ℝ) :
    dispE1 α c c' a N M Q E F S R H =
      ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
      ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
      ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, ∑ h ∈ hRange H,
        ((c e s₁ * c' f r₁ * c e s₂ * c' f r₂ * (α n₁ * α n₂) : ℝ) : ℂ) *
          qSum a h M Q (e * f * (s₁ * r₁)) (e * f * (s₂ * r₂)) n₁ n₂ := by
  unfold dispE1 qSum
  rw [Finset.sum_comm]; refine sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun s₁ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun s₂ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun r₂ _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]; refine sum_congr rfl fun n₁ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun n₂ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun q _ => ?_
  have h1 : q * (e * f) * (s₁ * r₁) = q * (e * f * (s₁ * r₁)) := mul_assoc _ _ _
  have h2 : q * (e * f) * (s₂ * r₂) = q * (e * f * (s₂ * r₂)) := mul_assoc _ _ _
  rw [h1, h2]
  split_ifs with hc
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _
    push_cast; ring
  · simp

/-- `∑_{n ∼ N} √gcd(n,m) ≤ 2N τ(m)`. -/
theorem sum_sqrt_gcd_le {N : ℝ} (hN : 0 ≤ N) {m : ℕ} (hm : m ≠ 0) :
    ∑ n ∈ dyadic N, Real.sqrt (n.gcd m) ≤ 2 * N * (m.divisors.card : ℝ) := by
  have step : ∀ n ∈ dyadic N, Real.sqrt (n.gcd m) ≤
      ∑ d ∈ m.divisors, if d ∣ n then Real.sqrt d else 0 := by
    intro n _
    have hmem : n.gcd m ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n m, hm⟩
    have := Finset.single_le_sum (f := fun d => if d ∣ n then Real.sqrt d else 0)
      (fun d _ => by positivity) hmem
    simpa [Nat.gcd_dvd_left] using this
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_comm]
  rw [show 2 * N * (m.divisors.card : ℝ) = ∑ _d ∈ m.divisors, 2 * N by
    rw [Finset.sum_const, nsmul_eq_mul]; ring]
  apply Finset.sum_le_sum
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((dyadic N).filter (fun n => d ∣ n)).card : ℝ) ≤ 2 * N / d := by
    have hsub : (dyadic N).filter (fun n => d ∣ n) ⊆ (Ioc 0 ⌊2 * N⌋₊).filter (fun n => d ∣ n) := by
      intro n hn
      simp only [Finset.mem_filter, dyadic, Finset.mem_Ioc] at hn ⊢
      exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at h1
    have h2 : ((⌊2 * N⌋₊ / d : ℕ) : ℝ) ≤ 2 * N / d := by
      rw [le_div_iff₀ hd']
      calc ((⌊2 * N⌋₊ / d : ℕ) : ℝ) * d = ((⌊2 * N⌋₊ / d * d : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self _ _
        _ ≤ 2 * N := Nat.floor_le (by positivity)
    exact (Nat.cast_le.mpr h1).trans h2
  have hsq : Real.sqrt d ≤ d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  calc (((dyadic N).filter (fun n => d ∣ n)).card : ℝ) * Real.sqrt d ≤ 2 * N / d * d :=
        mul_le_mul hcard hsq (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * N := by field_simp

/-- `∑_{t ≤ X} 1/φ(t) ≤ (1 + log X)²`. -/
theorem sum_inv_totient_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ t ∈ Icc 1 X, 1 / (t.totient : ℝ) ≤ (1 + Real.log X) ^ 2 := by
  have h := sum_fouvryTau_div_totient_le_real 1 (x := (X : ℝ)) (by exact_mod_cast hX)
  rw [Nat.floor_natCast, mul_one] at h
  refine le_trans ?_ h
  rw [← Finset.Icc_add_one_left_eq_Ioc]
  apply Finset.sum_le_sum
  intro t ht
  have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.mp ht).1; omega
  have := one_le_fouvryTau_succ 0 ht0
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast this

/-- `τ(n) ≤ C n^δ`. -/
theorem card_divisors_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨C, hC, h⟩ := fouvryTau_le_const_rpow (k := 2) (by norm_num) hδ
  exact ⟨C, hC, fun n hn => by have := h n hn; rwa [fouvryTau_two] at this⟩

/-- `1 + log X ≤ (1 + 1/δ) X^δ` for `X ≥ 1`. -/
theorem one_add_log_le_rpow {δ : ℝ} (hδ : 0 < δ) {X : ℝ} (hX : 1 ≤ X) :
    1 + Real.log X ≤ (1 + 1 / δ) * X ^ δ := by
  have h1 := Real.log_le_rpow_div (by linarith : 0 ≤ X) hδ
  have h2 : 1 ≤ X ^ δ := Real.one_le_rpow hX hδ.le
  have : X ^ δ / δ = 1 / δ * X ^ δ := by ring
  nlinarith

/-- Scale facts extracted from `CoreScales`. -/
theorem coreScales_facts {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hs : CoreScales ε c₀ x N M Q E F S R a) :
    Q ≤ N ∧ N ≤ c₀ * x ∧ Q * (E * F) * (S * R) ≤ 2 * x ∧
      N ^ ((3 : ℝ) / 2) * (S * R) ≤ 2 * x ^ (1 - 15 * ε / 2) ∧
      (|(a : ℝ)|) / (N * M) ≤ c₀ * x ^ (ε / 4) := by
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hN := hs.hN; have hM := hs.hM
  have hx0 : 0 < x := by linarith
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have hQN : Q ≤ N := by
    have h1 : Q * x ^ ε < N := by have := hs.hQN; rwa [lt_div_iff₀ hxe] at this
    have : Q ≤ Q * x ^ ε := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hx hε.le)
    linarith
  have hQE : Q * (E * F) ≤ N := by
    have h1 : Q * x ^ ε < N := by have := hs.hQN; rwa [lt_div_iff₀ hxe] at this
    have h2 : E * F ≤ x ^ ε :=
      hs.hEF.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    have : Q * (E * F) ≤ Q * x ^ ε := mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hNR : 1 / 2 ≤ N * R := by nlinarith
  have h51 := hs.h51a
  have hpow : x ^ (1 - 15 * ε / 2) ≤ x := by
    have : x ^ (1 - 15 * ε / 2) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    rwa [Real.rpow_one] at this
  have hNSR : N * (S * R) ≤ 2 * x := by
    have h2 : N * (S * R) ≤ 2 * (N ^ 2 * R ^ 2 * S) := by
      have : N ^ 2 * R ^ 2 * S = (N * R) * (N * (S * R)) := by ring
      rw [this]
      have : 0 ≤ N * (S * R) := by positivity
      nlinarith
    linarith
  refine ⟨hQN, ?_, ?_, ?_, ?_⟩
  · have := hs.hx₂; nlinarith
  · have : 0 ≤ S * R := by positivity
    nlinarith
  · have hsq : N ^ ((3 : ℝ) / 2) = N * Real.sqrt N := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hsN : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hNR' : Real.sqrt N * (1 / 2) ≤ N * R := by
      have : Real.sqrt N ≤ N := hsN
      nlinarith [Real.sqrt_nonneg N]
    rw [hsq]
    have : N ^ 2 * R ^ 2 * S = (N * R) * (N * (S * R)) := by ring
    have hnsr : 0 ≤ N * (S * R) := by positivity
    have : N * Real.sqrt N * (S * R) ≤ 2 * (N ^ 2 * R ^ 2 * S) := by
      have e : N * Real.sqrt N * (S * R) = Real.sqrt N * (N * (S * R)) := by ring
      rw [e, this]
      nlinarith
    linarith
  · have hNM : 0 < N * M := by positivity
    rw [div_le_iff₀ hNM]
    have h1 := hs.ha.le
    have h2 : x ^ (1 + ε / 4) = x * x ^ (ε / 4) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
    have h3 := hs.hx₁
    have : 0 ≤ x ^ (ε / 4) := by positivity
    nlinarith

-- PLACEHOLDER_M
end

end Goldbach1745928.V7.Lichtman
