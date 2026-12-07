import Goldbach1745928.V7.Spectral.LargeSieveHoloLinWeil
import Goldbach1745928.V7.Spectral.LargeSieveHoloRemSum

/-!
# Holomorphic part, `k = 2` linear term: summing the blocks (owner: spec1)

Blocks `G = q2^{k+1} ∈ [64πN, G₀]`, `G₀ = 64π(2N)⁶`, by the large sieve (`linMaj`):
`48πN²/G² + 16πNλ(G)/q`, summed `≪ 1 + N^{1+δ}/q`; blocks `G > G₀` by Weil:
`K(N) G^{-5/12}` with `K(N) ≪ N^{5/2}`, summed `≪ K(N) G₀^{-5/12} ≪ 1`.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

namespace HoloLin

open HoloRem

/-- The Weil threshold `G₀ = 64π(2N)⁶`. -/
def linG0 (N : ℝ) : ℝ := 64 * Real.pi * (2 * N) ^ 6

lemma linMaj_eq (q : ℕ) (hq : 1 ≤ q) (N G : ℝ) (hG : 0 < G) :
    linMaj q N G = 48 * Real.pi * N ^ 2 * (1 / G ^ (2 : ℝ)) +
      16 * Real.pi * N / q * lsLam q G := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold linMaj
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

/-- Small blocks. -/
lemma linSmall_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1 / 2 ≤ N → ∀ S : Finset ℕ,
      (∀ k ∈ S, 64 * Real.pi * N ≤ (q : ℝ) * 2 ^ (k + 1) ∧
        (q : ℝ) * 2 ^ (k + 1) ≤ linG0 N) →
      ∑ k ∈ S, linMaj q N ((q : ℝ) * 2 ^ (k + 1)) ≤ C * (1 + N ^ (1 + δ) / q) := by
  have hpi := Real.pi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δ₁ : ℝ := δ / 6 with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  set η : ℝ := δ₁ / 2 with hη
  have hη0 : 0 < η := by positivity
  set c : ℝ := 4 / ((δ₁ / 2) * Real.log 2) + 14 with hc
  have hc0 : 0 ≤ c := by positivity
  set K2 : ℝ := (1 - 1 / (2 : ℝ) ^ (2 : ℝ))⁻¹ with hK2
  set Kη : ℝ := (1 - 1 / (2 : ℝ) ^ η)⁻¹ with hKη
  have hK20 : 0 ≤ K2 := by rw [hK2]; norm_num
  have hKη0 : 0 ≤ Kη := by
    have : 1 < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη0
    have : 1 / (2 : ℝ) ^ η < 1 := by rw [div_lt_one (by linarith)]; exact this
    rw [hKη]; exact inv_nonneg.mpr (by linarith)
  set A : ℝ := 48 * Real.pi * K2 / (64 * Real.pi) ^ 2 with hA
  set B : ℝ := 16 * Real.pi * c * Kη * (64 * Real.pi) ^ (2 * η) * 2 ^ δ with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B, by positivity, fun q hq N hN S hS => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : 0 < N := by linarith
  set T := 64 * Real.pi * N with hT
  have hT0 : 0 < T := by positivity
  have hT1 : 1 ≤ T := by
    have : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    rw [hT]; nlinarith
  have hS1 : ∀ k ∈ S, T ≤ (q : ℝ) * 2 ^ (k + 1) := fun k hk => (hS k hk).1
  have hG0 : 0 < linG0 N := by unfold linG0; positivity
  -- λ(G) ≤ c G^η ≤ c G₀^{2η} G^{-η}
  have hterm : ∀ k ∈ S, linMaj q N ((q : ℝ) * 2 ^ (k + 1)) ≤
      48 * Real.pi * N ^ 2 * (1 / ((q : ℝ) * 2 ^ (k + 1)) ^ (2 : ℝ)) +
      16 * Real.pi * N / q * (c * linG0 N ^ (2 * η)) *
        (1 / ((q : ℝ) * 2 ^ (k + 1)) ^ η) := by
    intro k hk
    set G := (q : ℝ) * 2 ^ (k + 1) with hGdef
    have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    have hqG : (q : ℝ) ≤ G := by rw [hGdef]; nlinarith
    have hG : 0 < G := by linarith
    rw [linMaj_eq q hq N G hG]
    have hL := lsLam_le_rpow δ₁ hδ₁0 q hq G hqG
    rw [← hc, ← hη] at hL
    have hGG : G ^ η ≤ linG0 N ^ (2 * η) * (1 / G ^ η) := by
      have hGp : 0 < G ^ η := by positivity
      rw [mul_one_div, le_div_iff₀ hGp, ← Real.rpow_add hG,
        show η + η = 2 * η by ring]
      exact Real.rpow_le_rpow hG.le (hS k hk).2 (by positivity)
    have h16 : 0 ≤ 16 * Real.pi * N / q := by positivity
    have : lsLam q G ≤ c * linG0 N ^ (2 * η) * (1 / G ^ η) := by
      calc lsLam q G ≤ c * G ^ η := hL
        _ ≤ c * (linG0 N ^ (2 * η) * (1 / G ^ η)) := by gcongr
        _ = _ := by ring
    calc 48 * Real.pi * N ^ 2 * (1 / G ^ (2 : ℝ)) + 16 * Real.pi * N / q * lsLam q G
        ≤ 48 * Real.pi * N ^ 2 * (1 / G ^ (2 : ℝ)) +
          16 * Real.pi * N / q * (c * linG0 N ^ (2 * η) * (1 / G ^ η)) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have s1 := inv_dyadic_sum 2 two_pos q T hT0 S hS1
  have s2 := inv_dyadic_sum η hη0 q T hT0 S hS1
  rw [← hK2] at s1
  rw [← hKη] at s2
  have hTη : 1 / T ^ η ≤ 1 := by
    rw [div_le_one (by positivity)]; exact Real.one_le_rpow hT1 hη0.le
  have p1 : 48 * Real.pi * N ^ 2 * (K2 * (1 / T ^ (2 : ℝ))) = A := by
    rw [hA, hT, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hG0e : linG0 N ^ (2 * η) = (64 * Real.pi) ^ (2 * η) * (2 ^ δ * N ^ δ) := by
    unfold linG0
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by norm_num) hN0.le]
    congr 2 <;> · rw [hη, hδ₁]; push_cast; ring
  have p2 : 16 * Real.pi * N / q * (c * linG0 N ^ (2 * η)) * (Kη * (1 / T ^ η)) ≤
      B * (N ^ (1 + δ) / q) := by
    rw [hG0e, Real.rpow_add hN0, Real.rpow_one, hB]
    have h0 : 0 ≤ 16 * Real.pi * N / q * (c * ((64 * Real.pi) ^ (2 * η) *
        (2 ^ δ * N ^ δ))) * Kη := by positivity
    calc 16 * Real.pi * N / q * (c * ((64 * Real.pi) ^ (2 * η) * (2 ^ δ * N ^ δ))) *
          (Kη * (1 / T ^ η))
        = 16 * Real.pi * N / q * (c * ((64 * Real.pi) ^ (2 * η) * (2 ^ δ * N ^ δ))) *
          Kη * (1 / T ^ η) := by ring
      _ ≤ 16 * Real.pi * N / q * (c * ((64 * Real.pi) ^ (2 * η) * (2 ^ δ * N ^ δ))) *
          Kη * 1 := by gcongr
      _ = _ := by ring
  have hNq : 0 ≤ N ^ (1 + δ) / q := by positivity
  calc 48 * Real.pi * N ^ 2 * ∑ k ∈ S, 1 / ((q : ℝ) * 2 ^ (k + 1)) ^ (2 : ℝ) +
      16 * Real.pi * N / q * (c * linG0 N ^ (2 * η)) *
        ∑ k ∈ S, 1 / ((q : ℝ) * 2 ^ (k + 1)) ^ η
      ≤ 48 * Real.pi * N ^ 2 * (K2 * (1 / T ^ (2 : ℝ))) +
        16 * Real.pi * N / q * (c * linG0 N ^ (2 * η)) * (Kη * (1 / T ^ η)) := by
        gcongr
    _ ≤ A + B * (N ^ (1 + δ) / q) := by rw [p1]; linarith
    _ ≤ (A + B) * (1 + N ^ (1 + δ) / q) := by nlinarith

end HoloLin

end Goldbach1745928.V7.Spectral
