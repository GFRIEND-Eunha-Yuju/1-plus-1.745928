import Goldbach1745928.V7.Lichtman.DispersionWmAux14

/-!
# `LeafWmain` helpers XV: combining `wm_total_le`, `wm_layerC`, `wm_main_le` and the algebra
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

theorem wm_combine (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R Cl x : ℝ)
    (hN : 1 ≤ N) (hQ : 1 / 2 ≤ Q) (hE : 1 / 2 ≤ E) (hF : 1 / 2 ≤ F)
    (hS : 1 / 2 ≤ S) (hR : 1 / 2 ≤ R) (hz : 0 < z0 x)
    (hα : ∀ n, |α n| ≤ 1) (hαr : ∀ n, α n ≠ 0 → AllPrimeFactorsGt (z0 x) n)
    (hc : ∀ e s, |c e s| ≤ 1) (hc' : ∀ f r, |c' f r| ≤ 1)
    (hcs : ∀ e s, c e s ≠ 0 → AllPrimeFactorsGt (z0 x) s ∧ (e * s).Coprime a.natAbs)
    (hc'r : ∀ f r, c' f r ≠ 0 → AllPrimeFactorsGt (z0 x) r ∧ (f * r).Coprime a.natAbs)
    (hκ : 0 ≤ M * dyadicCutoffMass) (hLC0 : 0 < Real.log x ^ Cl) {W Λ : ℝ} (hW : 0 ≤ W)
    (hWn : ∀ n ∈ dyadic N, (n.primeFactors.card : ℝ) ≤ W)
    (hWρ : ∀ s ∈ dyadic S, ∀ r ∈ dyadic R, ((s * r).primeFactors.card : ℝ) ≤ W)
    (hWℓ : ∀ q ∈ qSetA a Q, ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ∀ s ∈ dyadic S, ∀ r ∈ dyadic R,
      ((q * (e * f) * (s * r)).primeFactors.card : ℝ) ≤ W)
    (hΛQ : ∑ n ∈ dyadic Q, (n.divisors.card : ℝ) / n ≤ Λ)
    (hΛE : ∑ n ∈ dyadic E, (n.divisors.card : ℝ) / n ≤ Λ)
    (hΛF : ∑ n ∈ dyadic F, (n.divisors.card : ℝ) / n ≤ Λ)
    (hΛS : ∑ n ∈ dyadic S, (n.divisors.card : ℝ) / n ≤ Λ)
    (hΛR : ∑ n ∈ dyadic R, (n.divisors.card : ℝ) / n ≤ Λ)
    (hP1 : 1 ≤ 8 * (Q * E * F)) (hPN : 8 * (Q * E * F) ≤ N)
    {T lN A' K₀ Cb D₁ D₃ L₂ : ℝ} (hT : 0 < T) (hCb : 0 ≤ Cb) (hlN : 0 < lN ^ A')
    (hL₂ : 0 < L₂) (hLC : L₂ ≤ Real.log x ^ Cl)
    (hB : ∑ ℓ ∈ Icc 1 ⌊8 * (Q * E * F)⌋₊, wmV α N ℓ ≤
      Cb * N ^ 2 / lN ^ A' + Cb * (8 * (Q * E * F)) * N * lN ^ K₀)
    (h1 : T / lN ^ A' ≤ D₁ / L₂)
    (h2 : 648 * Cb * T * lN ^ K₀ * (Q * E * F) * L₂ ≤ N)
    (h3 : (1 + Real.log (8 * (Q * E * F))) ^ (2 ^ 6) / T ≤ D₃ / L₂)
    (h4 : 2 * (1 + 2 * W) * L₂ * (Q * E * F) ≤ N) (h6 : 16 * W * L₂ ≤ z0 x)
    (h7 : 544 * W * Λ ^ 5 * L₂ ≤ z0 x) :
    |Ymain α c c' a N M Q E F S R Cl x - Xmain α c c' a N M Q E F S R| ≤
      (81 * Cb * D₁ + 1 + 486 * D₃ + 81 * 27 * 6 + 1) *
        ((M * dyadicCutoffMass) * N ^ 2 / ((Q * E * F) * L₂)) := by
  set κ := M * dyadicCutoffMass
  set P := Q * E * F
  have hP : 0 < P := by positivity
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hΛ0 : 0 ≤ Λ := (sum_nonneg fun n (_ : n ∈ dyadic Q) => by positivity).trans hΛQ
  have hh : 0 ≤ N / Real.log x ^ Cl := by positivity
  have tot := wm_total_le α c c' a N M Q E F S R Cl x hN hS hR hz hα hαr hc hc' hcs hc'r hκ hh
    hWn hWρ hWℓ hΛS hΛR
  have hcc : 0 ≤ 9 * (16 * W * (N + 1) * N / z0 x) + 4 * (N + 1) ^ 2 * (16 * W / z0 x) := by
    positivity
  have lc := wm_layerC α N hN0 (qSetA a Q) (filter_subset _ _) hQ hE hF hκ hh hz hW hcc
    hΛQ hΛE hΛF
  have hm := wm_main_le α hα hN (qSetA a Q) (dyadic E) (dyadic F) hP1 hPN
    (fun q hq e he f hf => by
      obtain ⟨b1, b2⟩ := wm_qef_bounds hQ hE hF (mem_filter.mp hq).1 he hf
      refine ⟨?_, b2⟩
      have : (0 : ℝ) < ((q * (e * f) : ℕ) : ℝ) := hP.trans b1
      exact_mod_cast this) hT hB
  have ta := wm_alg_a (N := N) hκ hP hCb hlN hL₂ h1
  have tb := wm_alg_b (K₀ := K₀) hκ hN0 hP hL₂ h2
  have tc := wm_alg_c (N := N) hκ hP hT hL₂ h3
  have td := wm_alg_d hN hP (by linarith) hW hz hL₂ hLC h4 h6
  have te := wm_alg_e hκ hN hP hW hz hΛ0 hL₂ h7
  have hU : 0 ≤ κ * N ^ 2 / (P * L₂) := by positivity
  have hmain : 81 * κ / P * ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
      wmV α N (q * (e * f)) ≤ 81 * κ / P * (T * (Cb * N ^ 2 / lN ^ A' +
        Cb * (8 * P) * N * lN ^ K₀) + (1 / T) * (6 * N ^ 2 *
          (1 + Real.log (8 * P)) ^ (2 ^ 6))) :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  have hd : 81 * 27 * κ * wmEaR N (N / Real.log x ^ Cl) (z0 x) W P ≤
      81 * 27 * 6 * (κ * N ^ 2 / (P * L₂)) := by
    have := mul_le_mul_of_nonneg_left td (show 0 ≤ 81 * 27 * κ by positivity)
    have e : κ * N ^ 2 / (P * L₂) = κ * (N ^ 2 / (P * L₂)) := by ring
    rw [e]; linarith
  have e1 : 81 * κ / P * (T * (Cb * N ^ 2 / lN ^ A' + Cb * (8 * P) * N * lN ^ K₀) +
      (1 / T) * (6 * N ^ 2 * (1 + Real.log (8 * P)) ^ (2 ^ 6))) =
      81 * κ / P * (T * (Cb * N ^ 2 / lN ^ A')) + 81 * κ / P * (T * (Cb * (8 * P) * N * lN ^ K₀))
        + 81 * κ / P * ((1 / T) * (6 * N ^ 2 * (1 + Real.log (8 * P)) ^ (2 ^ 6))) := by ring
  rw [e1] at hmain
  linarith

end

end Goldbach1745928.V7.Lichtman
