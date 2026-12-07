import Goldbach1745928.V7.Transfer.UpperProj
import Goldbach1745928.V7.Transfer.UpperFL

/-!
# Upper certificate (A): the residual Rosser–Iwaniec step

`resid_mass_upper`: uniformly for residual cutoffs `Z ∈ [h₀, 1]` (`ξ ≤ Z`) and levels `cap`
with `1 < cap/Z ≤ s₁`, for large even `N`,
`V(w) · M_w⁺(resL N ξ Z, D) ≤ (F(cap/Z) + ρ) (4/(2e^γ)) (1+θ) C(N)/(Z log N)`,
`D = ⌊N^cap⌋ + 1` (V7 (P3) + Rosser–Iwaniec + Mertens).
-/

open Filter Finset

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.Projection MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem resid_mass_upper {n m₀ : ℕ} (hn : 0 < n) {h₀ s₁ ρ θ : ℝ} (hh₀ : 0 < h₀) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hEven : Even N, ∀ Z cap : ℝ, h₀ ≤ Z → Z ≤ 1 → (m₀ : ℝ) / n ≤ Z →
      1 < cap / Z → cap / Z ≤ s₁ →
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
          (goldbachS1BoundingSieve N hEven 0 ((N : ℝ) ^ ((m₀ : ℝ) / n))) *
        admittedMass (cubicAccept ((⌊(N : ℝ) ^ cap⌋₊ + 1 : ℕ) : ℝ) 1)
          AnalyticNumberTheory.Sieve.goldbachNu [] (resL N ((m₀ : ℝ) / n) Z) ≤
      (jr1965F (cap / Z) + ρ) *
        (4 / Sieve.normConst * (1 + θ) * singularFactor N / (Z * Real.log N)) := by
  have hnc := Sieve.normConst_pos
  obtain ⟨Kc, hK1, hloc⟩ := goldbachS1_exists_dimensionOneLocalProductBound
  obtain ⟨z₀, hz₀⟩ := Sieve.rosserIwaniecUpper Kc ρ s₁ hK1 hρ
  obtain ⟨N₁, hN₁⟩ := sieveProduct_S1_upper hh₀ hθ hθ1
  have hzN : Tendsto (fun N : ℕ => (N : ℝ) ^ h₀) atTop atTop :=
    (tendsto_rpow_atTop hh₀).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hzN.eventually_ge_atTop (max z₀ 2)).and (eventually_ge_atTop (max N₁ 2)))
  refine ⟨N₀, fun N hN hEven Z cap hZ hZ1 hξZ hs1 hs2 => ?_⟩
  obtain ⟨hz, hN2⟩ := hN₀ N hN
  have hN2' : 2 ≤ N := (le_max_right _ _).trans hN2
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hl : 0 < Real.log N := Real.log_pos hN1
  have hZ0 : 0 < Z := hh₀.trans_le hZ
  set S := goldbachS1BoundingSieve N hEven 0 ((N : ℝ) ^ Z)
  set z := (N : ℝ) ^ Z
  have hzz : (N : ℝ) ^ h₀ ≤ z := Real.rpow_le_rpow_of_exponent_le hN1.le hZ
  have hcap0 : 0 < cap := by
    have := (lt_div_iff₀ hZ0).mp hs1; linarith
  set Δ := (N : ℝ) ^ cap
  have hlogz : Real.log z = Z * Real.log N := Real.log_rpow (by linarith) _
  have hlogΔ : Real.log Δ = cap * Real.log N := Real.log_rpow (by linarith) _
  have hseq : cap / Z = Real.log Δ / Real.log z := by
    rw [hlogz, hlogΔ, mul_div_mul_right _ _ hl.ne']
  have hcut : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    have hp' : p ∈ goldbachS1SiftingPrimes N z := by
      rwa [show S.prodPrimes = goldbachS1ProdPrimes N z from rfl,
        goldbachS1ProdPrimes_primeFactors] at hp
    exact (Nat.lt_ceil.mp (mem_goldbachS1SiftingPrimes_iff.mp hp').1).le
  have hR := hz₀ S z Δ (cap / Z) ((le_max_left _ _).trans (hz.trans hzz))
    ((le_max_right _ _).trans (hz.trans hzz)) (by positivity) (hloc N hEven 0 z) hcut hseq hs1 hs2
  have hD1 : 1 < ⌊Δ⌋₊ + 1 := by
    have : 1 ≤ Δ := Real.one_le_rpow hN1.le hcap0.le
    have : 1 ≤ ⌊Δ⌋₊ := Nat.one_le_floor_iff _ |>.mpr this
    omega
  have hP := proj_upper (m₀ := m₀) (by omega : 1 < N) hEven hn hZ1 hξZ hD1
  have hV := hN₁ N ((le_max_left _ _).trans hN2) hEven 0 Z hZ
  rw [two_exp_neg_gamma] at hV
  have hF0 : 0 ≤ jr1965F (cap / Z) + ρ := by
    have := one_le_jr1965F (u := cap / Z) hs1.le
    linarith
  have hpos : 0 < Z * Real.log N := by positivity
  have hVb : AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S ≤
      4 / Sieve.normConst * (1 + θ) * singularFactor N / (Z * Real.log N) := by
    rw [le_div_iff₀ hpos]; exact hV
  exact hP.trans (hR.trans (mul_le_mul_of_nonneg_left hVb hF0))

end Goldbach1745928.V7.Transfer
