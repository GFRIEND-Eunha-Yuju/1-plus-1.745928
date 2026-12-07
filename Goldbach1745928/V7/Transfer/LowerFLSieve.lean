import Goldbach1745928.V7.Transfer.LowerFLMertens
import Goldbach1745928.V7.Transfer.LowerFLBox
import Goldbach1745928.V7.Sieve.RosserProof
import MathlibNt.SieveTheory.LiLiuGoldbachS1LocalProduct

/-!
# Fundamental-lemma certificate: the small-prime main term

`fl_mainSum_lower`: for `4ξ ≤ ε` with `e² e^{-ε/(2ξ)} ≤ θ/(4·2e^γ)`, for large even `N`,
the lower Rosser weight of `P = ∏_{p < N^ξ, p ∤ N} p` at level `⌊N^ε/2⌋ + 1` satisfies
`∑_{e ∣ P} λ⁻(e)/φ(e) ≥ (4/(2e^γ)) (1-θ) C(N)/(ξ log N)`
(Rosser–Iwaniec lower bound at `s ≥ ε/(2ξ)` and Mertens).
-/

open Filter Finset
open scoped Topology

namespace Goldbach1745928.V7.Transfer

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

/-- The FL level `⌊N^ε/2⌋ + 1`. -/
noncomputable def flLevel (N : ℕ) (ε : ℝ) : ℕ := ⌊(N : ℝ) ^ ε / 2⌋₊ + 1

theorem two_exp_neg_gamma : 2 * Real.exp (-Real.eulerMascheroniConstant) = 4 / Sieve.normConst := by
  unfold Sieve.normConst jr1965DelayConstant
  rw [Real.exp_neg]; field_simp; ring

theorem fl_mainSum_lower {ξ ε θ : ℝ} (hξ : 0 < ξ) (hξε : 4 * ξ ≤ ε) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hκ : Real.exp 2 * Real.exp (-(ε / (2 * ξ))) ≤ θ / (4 * Sieve.normConst)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      4 / Sieve.normConst * (1 - θ) * singularFactor N / (ξ * Real.log N) ≤
        ∑ e ∈ (flP N ξ).divisors, flSmall N ξ (flLevel N ε) e / (e.totient : ℝ) := by
  have hε : 0 < ε := by linarith
  have hnc := Sieve.normConst_pos
  obtain ⟨Kc, hK1, hloc⟩ := goldbachS1_exists_dimensionOneLocalProductBound
  obtain ⟨z₀, hz₀⟩ := Sieve.rosserIwaniecLower Kc (θ / 4) (ε / ξ) hK1 (by positivity)
  obtain ⟨N₁, hN₁⟩ := FLMertens.sieveProduct_S1_lower hξ (η := θ / 4) (by positivity) (by linarith)
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzN : Tendsto (fun N : ℕ => (N : ℝ) ^ ξ) atTop atTop :=
    (tendsto_rpow_atTop hξ).comp tendsto_natCast_atTop_atTop
  have ev := ((hzN.eventually_ge_atTop (max z₀ 2)).and
    (hlogN.eventually_ge_atTop (2 * Real.log 2 / ε + 1))).and (eventually_ge_atTop (max N₁ 2))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN hEven => ?_⟩
  obtain ⟨⟨hz, hlog⟩, hN2⟩ := hN₀ N hN
  have hN2' : 2 ≤ N := (le_max_right _ _).trans hN2
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hl : 0 < Real.log N := Real.log_pos hN1
  set S := goldbachS1BoundingSieve N hEven 0 ((N : ℝ) ^ ξ)
  set z := (N : ℝ) ^ ξ
  set Δ := (N : ℝ) ^ ε / 2
  have hlogz : Real.log z = ξ * Real.log N := Real.log_rpow (by linarith) _
  have hlogΔ : Real.log Δ = ε * Real.log N - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by linarith)]
  set s := Real.log Δ / Real.log z
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hseq : s = (ε * Real.log N - Real.log 2) / (ξ * Real.log N) := by
    simp only [s]; rw [hlogz, hlogΔ]
  have hs_le : s ≤ ε / ξ := by
    rw [hseq, div_le_div_iff₀ (by positivity) hξ]; nlinarith
  have hs_ge : ε / (2 * ξ) ≤ s := by
    rw [hseq, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * Real.log 2 ≤ ε * Real.log N := by
      have h1 : 2 * Real.log 2 / ε ≤ Real.log N := by linarith
      rw [div_le_iff₀ hε] at h1; linarith
    nlinarith
  have hs2 : 2 ≤ s := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hs_ge
  have hcut : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    have hp' : p ∈ goldbachS1SiftingPrimes N z := by
      rwa [show S.prodPrimes = goldbachS1ProdPrimes N z from rfl,
        goldbachS1ProdPrimes_primeFactors] at hp
    exact (Nat.lt_ceil.mp (mem_goldbachS1SiftingPrimes_iff.mp hp').1).le
  have hR := hz₀ S z Δ s ((le_max_left _ _).trans hz) ((le_max_right _ _).trans hz)
    (by positivity) (hloc N hEven 0 z) hcut rfl hs2 hs_le
  rw [goldbachS1BoundingSieve_mainSum_eq_totientSum] at hR
  have hV := hN₁ N ((le_max_left _ _).trans hN2) hEven 0
  -- the Jurkat–Richert value is close to the limit
  have hf : 1 - θ / 4 ≤ jr1965f s := by
    rw [Sieve.jr1965f_eq_normConst_mul_vf]
    have hm := Sieve.monotoneOn_vf (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < ε / (2 * ξ)))
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < s)) hs_ge
    have ha := Sieve.abs_vf_sub_limit_le (s := ε / (2 * ξ))
      (by rw [le_div_iff₀ (by positivity)]; linarith)
    have hb := (abs_le.mp ha).1
    have : 1 - θ / 4 ≤ Sieve.normConst * Sieve.vf (ε / (2 * ξ)) := by
      have e1 : Sieve.normConst * (1 / Sieve.normConst) = 1 := by field_simp
      have e2 : Sieve.normConst * (θ / (4 * Sieve.normConst)) = θ / 4 := by field_simp
      nlinarith
    nlinarith
  have hVnn := Sieve.sieveProduct_nonneg S
  have hC : 0 < singularFactor N := mul_pos universalFactor_pos (by
    unfold divisorFactor
    exact Finset.prod_pos fun p hp => by
      have : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_pos (by linarith) (by linarith))
  rw [two_exp_neg_gamma] at hV
  have hpos : 0 < ξ * Real.log N := by positivity
  rw [div_le_iff₀ hpos]
  have hM : (jr1965f s - θ / 4) * AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S ≤
      ∑ e ∈ (flP N ξ).divisors, flSmall N ξ (flLevel N ε) e / (e.totient : ℝ) := hR
  have h3 : (1 - θ / 2) * (AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S * (ξ * Real.log N))
      ≤ (∑ e ∈ (flP N ξ).divisors, flSmall N ξ (flLevel N ε) e / (e.totient : ℝ)) *
        (ξ * Real.log N) := by
    have := mul_le_mul_of_nonneg_right
      (le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 - θ / 2 ≤ jr1965f s - θ / 4) hVnn) hM)
      hpos.le
    linarith
  have h4 : (1 - θ / 2) * (4 / Sieve.normConst * (1 - θ / 4) * singularFactor N) ≤
      (1 - θ / 2) * (AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S * (ξ * Real.log N)) :=
    mul_le_mul_of_nonneg_left hV (by linarith)
  have h5 : 4 / Sieve.normConst * (1 - θ) * singularFactor N ≤
      (1 - θ / 2) * (4 / Sieve.normConst * (1 - θ / 4) * singularFactor N) := by
    have hq : 0 ≤ 4 / Sieve.normConst * singularFactor N := by positivity
    nlinarith [mul_nonneg hq (by positivity : (0 : ℝ) ≤ θ * θ / 8)]
  linarith

end Goldbach1745928.V7.Transfer
