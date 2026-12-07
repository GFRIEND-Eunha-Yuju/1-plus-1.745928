import Goldbach1745928.V7.Transfer.UpperFL

/-!
# Fundamental lemma in `V(w)` form

`fl_V_bounds`: for `4ξ ≤ ε` with `e² e^{-ε/(2ξ)} ≤ θ/(4·2e^γ)`, for large even `N`,
with `V = V(N^ξ)` the sieve product,
`smallMass λ⁺ ≤ (1+θ) V` and `(1-θ) V ≤ smallMass λ⁻` (Rosser–Iwaniec at `s ≥ ε/(2ξ)`).
-/

open Filter Finset
open scoped Topology

namespace Goldbach1745928.V7.Transfer

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

/-- The sieve product `V(N^ξ)`. -/
noncomputable def Vw (N : ℕ) (hEven : Even N) (ξ : ℝ) : ℝ :=
  AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    (goldbachS1BoundingSieve N hEven 0 ((N : ℝ) ^ ξ))

theorem Vw_nonneg (N : ℕ) (hEven : Even N) (ξ : ℝ) : 0 ≤ Vw N hEven ξ :=
  Sieve.sieveProduct_nonneg _

theorem fl_V_bounds {ξ ε θ : ℝ} (hξ : 0 < ξ) (hξε : 4 * ξ ≤ ε) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hκ : Real.exp 2 * Real.exp (-(ε / (2 * ξ))) ≤ θ / (4 * Sieve.normConst)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hEven : Even N,
      smallMass N ξ (flSmallU N ξ (flLevel N ε)) ≤ (1 + θ) * Vw N hEven ξ ∧
      (1 - θ) * Vw N hEven ξ ≤ smallMass N ξ (flSmall N ξ (flLevel N ε)) := by
  have hε : 0 < ε := by linarith
  have hnc := Sieve.normConst_pos
  obtain ⟨Kc, hK1, hloc⟩ := goldbachS1_exists_dimensionOneLocalProductBound
  obtain ⟨z₀, hz₀⟩ := Sieve.rosserIwaniecUpper Kc (θ / 4) (ε / ξ) hK1 (by positivity)
  obtain ⟨z₁, hz₁⟩ := Sieve.rosserIwaniecLower Kc (θ / 4) (ε / ξ) hK1 (by positivity)
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzN : Tendsto (fun N : ℕ => (N : ℝ) ^ ξ) atTop atTop :=
    (tendsto_rpow_atTop hξ).comp tendsto_natCast_atTop_atTop
  have ev := ((hzN.eventually_ge_atTop (max (max z₀ z₁) 2)).and
    (hlogN.eventually_ge_atTop (2 * Real.log 2 / ε + 1))).and (eventually_ge_atTop 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN hEven => ?_⟩
  obtain ⟨⟨hz, hlog⟩, hN2⟩ := hN₀ N hN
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
  have hzz : z₀ ≤ z ∧ z₁ ≤ z ∧ 2 ≤ z :=
    ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz,
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz, (le_max_right _ _).trans hz⟩
  have hRU := hz₀ S z Δ s hzz.1 hzz.2.2 (by positivity) (hloc N hEven 0 z) hcut rfl
    (by linarith) hs_le
  have hRL := hz₁ S z Δ s hzz.2.1 hzz.2.2 (by positivity) (hloc N hEven 0 z) hcut rfl hs2 hs_le
  rw [goldbachS1BoundingSieve_mainSum_eq_totientSum] at hRU hRL
  have hF : jr1965F s ≤ 1 + θ / 4 := by
    rw [Sieve.jr1965F_eq_normConst_mul_vF]
    have hm := Sieve.antitoneOn_vF (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < ε / (2 * ξ)))
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < s)) hs_ge
    have ha := Sieve.abs_vF_sub_limit_le (s := ε / (2 * ξ))
      (by rw [le_div_iff₀ (by positivity)]; linarith)
    have hb := (abs_le.mp ha).2
    have : Sieve.normConst * Sieve.vF (ε / (2 * ξ)) ≤ 1 + θ / 4 := by
      have e1 : Sieve.normConst * (1 / Sieve.normConst) = 1 := by field_simp
      have e2 : Sieve.normConst * (θ / (4 * Sieve.normConst)) = θ / 4 := by field_simp
      nlinarith
    nlinarith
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
  have hM1 : smallMass N ξ (flSmallU N ξ (flLevel N ε)) ≤
      (jr1965F s + θ / 4) * AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := hRU
  have hM2 : (jr1965f s - θ / 4) * AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S ≤
      smallMass N ξ (flSmall N ξ (flLevel N ε)) := hRL
  refine ⟨hM1.trans (mul_le_mul_of_nonneg_right (by linarith) hVnn),
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hVnn) hM2⟩

end Goldbach1745928.V7.Transfer
