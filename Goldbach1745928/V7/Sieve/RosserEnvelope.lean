import Goldbach1745928.V7.Sieve.RosserFactors
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserDensityEndpointDirect
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147JurkatRichertInterval
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDensityBoundingSieveBridge

/-!
# Uniform bounds for Suzuki's error envelope on `[1, s₁]`, both parities
-/

noncomputable section

open Set Filter Topology

namespace Goldbach1745928.V7.Sieve

open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

/-- `s² T̂^±(s) ≤ 2` for `s > 0`. -/
theorem weightedHat_le_two (H : Section13HatLayers) (hH : Section13HatContract H 2)
    (sign : ErrorSign) {s : ℝ} (hs : 0 < s) : weightedHat H sign s ≤ 2 := by
  cases sign with
  | plus =>
    by_cases hs3 : s ≤ 3
    · rw [hH.initial_plus s hs (by norm_num; linarith)]; norm_num
    · have h3s : 3 < s := lt_of_not_ge hs3
      have hanti := weightedHat_antitoneOn_Icc_closed hH .plus (M := s)
        (s := 3) (by norm_num [ErrorSign.epsilon])
      have hle := hanti ⟨le_rfl, h3s.le⟩ ⟨h3s.le, le_rfl⟩ h3s.le
      rw [hH.initial_plus 3 (by norm_num) (by norm_num)] at hle
      linarith
  | minus =>
    by_cases hs2 : s ≤ 2
    · rw [hH.initial_minus s hs (by linarith)]
    · have h2s : 2 < s := lt_of_not_ge hs2
      have hanti := weightedHat_antitoneOn_Icc_closed hH .minus (M := s)
        (s := 2) (by norm_num [ErrorSign.epsilon])
      have hle := hanti ⟨le_rfl, h2s.le⟩ ⟨h2s.le, le_rfl⟩ h2s.le
      rw [hH.initial_minus 2 (by norm_num) (by norm_num)] at hle
      exact hle

/-- The error envelope is at most `2^{s₁+1}` on `[1, s₁]` once `s₁^d ≤ log D`. -/
theorem errorEnvelope_le_window (H : Section13HatLayers) (hH : Section13HatContract H 2)
    (N : ℕ) {D d s s₁ : ℝ} (hd : 0 ≤ d) (hD : 1 < D) (hlog : s₁ ^ d ≤ Real.log D)
    (hslo : 1 ≤ s) (hshi : s ≤ s₁) :
    errorEnvelope H N D d s ≤ 2 ^ s₁ * 2 := by
  have hs0 : 0 ≤ s := by linarith
  have hsd : s ^ d ≤ s₁ ^ d := Real.rpow_le_rpow hs0 hshi hd
  have hlogpos : 0 < Real.log D := Real.log_pos hD
  have hratio : s ^ d / Real.log D ≤ 1 := (div_le_one hlogpos).2 (hsd.trans hlog)
  have hbase0 : 0 ≤ 1 + s ^ d / Real.log D := by positivity
  have hperturb : (1 + s ^ d / Real.log D) ^ s ≤ 2 ^ s₁ :=
    calc (1 + s ^ d / Real.log D) ^ s ≤ (2 : ℝ) ^ s :=
          Real.rpow_le_rpow hbase0 (by linarith) hs0
      _ ≤ 2 ^ s₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hshi
  have hT : 0 ≤ H.T (ErrorSign.ofDepth N) s :=
    (hH.positive _ s (by linarith)).le
  have hw := weightedHat_le_two H hH (ErrorSign.ofDepth N) (s := s) (by linarith)
  unfold weightedHat at hw
  have hsT : s * H.T (ErrorSign.ofDepth N) s ≤ 2 := by nlinarith
  unfold errorEnvelope
  simp only [Section13HatLayers.kappaHat, sub_self, zero_add, Real.rpow_one]
  calc (1 + s ^ d / Real.log D) ^ s * s * H.T (ErrorSign.ofDepth N) s =
        (1 + s ^ d / Real.log D) ^ s * (s * H.T (ErrorSign.ofDepth N) s) := by ring
    _ ≤ 2 ^ s₁ * 2 := mul_le_mul hperturb hsT (by positivity) (by positivity)

/-- Uniform scalar absorption of the Suzuki error on `[1, s₁]`, all depths. -/
theorem eventually_suzuki_error_window (H : Section13HatLayers)
    (hH : Section13HatContract H 2) {C K d Δ ρ s₁ : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hΔ : 0 < Δ) (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in atTop, ∀ N : ℕ, ∀ s : ℝ, 1 ≤ s → s ≤ s₁ →
      0 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s * (Real.log D) ^ (-Δ) ∧
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s * (Real.log D) ^ (-Δ) < ρ := by
  have hdecay : Tendsto (fun D : ℝ => (Real.log D) ^ (-Δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hΔ).comp Real.tendsto_log_atTop
  let A : ℝ := C * Real.exp (Real.sqrt K) * (2 ^ s₁ * 2)
  have hsmall : ∀ᶠ D : ℝ in atTop, A * (Real.log D) ^ (-Δ) < ρ := by
    have hmul : Tendsto (fun D : ℝ => A * (Real.log D) ^ (-Δ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A) atTop (𝓝 A)).mul hdecay)
    exact (tendsto_order.1 hmul).2 ρ hρ
  have hlargeLog : ∀ᶠ D : ℝ in atTop, s₁ ^ d ≤ Real.log D :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (s₁ ^ d))
  filter_upwards [hsmall, hlargeLog, eventually_gt_atTop (1 : ℝ)] with D hsmallD hlogD hD
  intro N s hslo hshi
  have hE := errorEnvelope_le_window H hH N hd hD hlogD hslo hshi
  have hE0 : 0 ≤ errorEnvelope H N D d s :=
    errorEnvelope_nonneg H N hD (by linarith)
      (hH.positive (ErrorSign.ofDepth N) s (by linarith)).le
  have hdecay0 : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg (Real.log_pos hD).le _
  refine ⟨by positivity, ?_⟩
  calc C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s * (Real.log D) ^ (-Δ) ≤
        A * (Real.log D) ^ (-Δ) := by
          apply mul_le_mul_of_nonneg_right _ hdecay0
          exact mul_le_mul_of_nonneg_left hE (mul_nonneg hC (Real.exp_pos _).le)
    _ < ρ := hsmallD

end Goldbach1745928.V7.Sieve
