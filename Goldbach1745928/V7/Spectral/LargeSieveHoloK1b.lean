import Goldbach1745928.V7.Spectral.LargeSieveHoloK1a
import Goldbach1745928.V7.Spectral.LargeSieveL7Mod
import Goldbach1745928.V7.Spectral.LargeSieveHoloG
import Goldbach1745928.V7.Spectral.LargeSieveHoloW3

/-!
# Holomorphic strong large sieve, K1b: kernel facts for the small-modulus range (owner: yuju)

`g = holoG (holoS n) (holoWt K)`, `K ≥ 1`: `|g| sin² v ≤ 2e³`, `|g(v)| ≤ 2e³(π/2)²/v²`,
`|∫_0^b g| ≤ e²π/(2b)`, `1 − cos v ≤ sin² v`; derivative of `θ ↦ trigForm c θ … sin`.
-/

noncomputable section

open Real MeasureTheory Set Finset

namespace Goldbach1745928.V7.Spectral.HK1

open L7 P3

lemma r_facts {K : ℝ} (hK : 1 ≤ K) :
    0 < Real.exp (-1 / K) ∧ Real.exp (-1 / K) < 1 ∧ 1 ≤ Real.exp 1 ^ 2 * Real.exp (-1 / K) ^ 2 := by
  have hK0 : 0 < K := by linarith
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_neg_of_pos (by positivity)), ?_⟩
  rw [← mul_pow, ← Real.exp_add]
  have : 0 ≤ 1 + -1 / K := by
    rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hK0]; exact hK
  exact one_le_pow₀ (Real.one_le_exp this)

lemma g_sin_sq_le {K : ℝ} (hK : 1 ≤ K) (n : ℕ) (hn : (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1)
    (v : ℝ) : |holoG (holoS n) (holoWt K) v| * Real.sin v ^ 2 ≤ 2 * Real.exp 1 ^ 3 := by
  obtain ⟨hr0, hr1, hre⟩ := r_facts hK
  set r := Real.exp (-1 / K)
  have hb := holoG_bound K (by linarith) n hn v
  have hD : 0 < (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin v ^ 2 := by
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  have he := Real.exp_pos 1
  calc |holoG (holoS n) (holoWt K) v| * Real.sin v ^ 2
      ≤ 8 * Real.exp 1 / ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin v ^ 2) * Real.sin v ^ 2 := by
        gcongr
    _ ≤ 2 * Real.exp 1 ^ 3 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hD]
        have h1 : 0 ≤ (1 - r ^ 2) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ Real.sin v ^ 2 := sq_nonneg _
        have h3 := mul_le_mul_of_nonneg_left hre (mul_nonneg (by positivity : (0:ℝ) ≤ 8 * Real.exp 1) h2)
        have h4 : 0 ≤ 2 * Real.exp 1 ^ 3 * (1 - r ^ 2) ^ 2 := by positivity
        have e : 2 * Real.exp 1 ^ 3 * ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin v ^ 2) =
            2 * Real.exp 1 ^ 3 * (1 - r ^ 2) ^ 2 +
              8 * Real.exp 1 * Real.sin v ^ 2 * (Real.exp 1 ^ 2 * r ^ 2) := by ring
        rw [e]; linarith

lemma one_sub_cos_le_sin_sq {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ π / 2) :
    1 - Real.cos v ≤ Real.sin v ^ 2 := by
  have hc0 : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  have hc1 : Real.cos v ≤ 1 := Real.cos_le_one v
  rw [Real.sin_sq]
  nlinarith

lemma g_le_inv_sq {K : ℝ} (hK : 1 ≤ K) (n : ℕ) (hn : (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1)
    {v : ℝ} (h0 : 0 < v) (h1 : v ≤ π / 2) :
    |holoG (holoS n) (holoWt K) v| ≤ 2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 / v ^ 2 := by
  have hs : 2 / π * v ≤ Real.sin v := mul_le_sin h0.le h1
  have hpi := Real.pi_pos
  have hs0 : 0 < 2 / π * v := by positivity
  have hsq : (2 / π * v) ^ 2 ≤ Real.sin v ^ 2 := pow_le_pow_left₀ hs0.le hs 2
  have hg := g_sin_sq_le hK n hn v
  have hga := abs_nonneg (holoG (holoS n) (holoWt K) v)
  have : |holoG (holoS n) (holoWt K) v| * (2 / π * v) ^ 2 ≤ 2 * Real.exp 1 ^ 3 :=
    (mul_le_mul_of_nonneg_left hsq hga).trans hg
  rw [le_div_iff₀ (by positivity)]
  calc |holoG (holoS n) (holoWt K) v| * v ^ 2
      = |holoG (holoS n) (holoWt K) v| * (2 / π * v) ^ 2 * (π / 2) ^ 2 := by field_simp
    _ ≤ _ := by gcongr

lemma int_g_le {K : ℝ} (hK : 1 ≤ K) (n : ℕ) {b : ℝ} (h0 : 0 < b) (h1 : b ≤ π / 2) :
    |∫ v in (0 : ℝ)..b, holoG (holoS n) (holoWt K) v| ≤ Real.exp 1 ^ 2 * (π / 2) / b := by
  obtain ⟨hr0, hr1, hre⟩ := r_facts hK
  have hb := integral_holoG_bound K (by linarith) n b
  set r := Real.exp (-1 / K)
  have hpi := Real.pi_pos
  have hs : 2 / π * b ≤ Real.sin b := mul_le_sin h0.le h1
  have hs0 : 0 < 2 / π * b := by positivity
  have hsin : 0 < Real.sin b := lt_of_lt_of_le hs0 hs
  have hD : 2 * r * Real.sin b ≤
      Real.sqrt ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin b ^ 2) := by
    rw [show 2 * r * Real.sin b = Real.sqrt ((2 * r * Real.sin b) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 - r ^ 2)])
  refine hb.trans ?_
  have he := Real.exp_pos 1
  have her : 1 ≤ Real.exp 1 * r := by
    have hp := mul_pos he hr0
    by_contra hlt; push Not at hlt
    have : (Real.exp 1 * r) ^ 2 < 1 := by nlinarith
    rw [mul_pow] at this; linarith
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hD) h0]
  calc 2 * Real.exp 1 * b = 2 * Real.exp 1 * (π / 2) * (2 / π * b) := by field_simp
    _ ≤ 2 * Real.exp 1 * (π / 2) * Real.sin b := by gcongr
    _ ≤ 2 * Real.exp 1 * (π / 2) * Real.sin b * (Real.exp 1 * r) := by
        have : 0 ≤ 2 * Real.exp 1 * (π / 2) * Real.sin b := by positivity
        nlinarith
    _ = Real.exp 1 ^ 2 * (π / 2) * (2 * r * Real.sin b) := by ring
    _ ≤ _ := by gcongr

lemma hasDerivAt_trigForm_sin (c : ℕ) (M : Finset ℤ) (α β : ℤ → ℂ) (θ : ℝ) :
    HasDerivAt (fun θ => trigForm c θ M M α β Real.sin)
      (((4 * π / c : ℝ) : ℂ) * trigForm c θ M M (wSq α) (wSq β) Real.cos) θ := by
  unfold trigForm
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun m hm => ?_
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun n hn => ?_
  have h1 : HasDerivAt (fun θ : ℝ => 4 * π * θ * Real.sqrt m * Real.sqrt n / c)
      (4 * π * Real.sqrt m * Real.sqrt n / c) θ := by
    have := ((((hasDerivAt_id θ).const_mul (4 * π)).mul_const (Real.sqrt m)).mul_const
      (Real.sqrt n)).div_const (c : ℝ)
    simpa using this
  have h2 := (h1.sin.ofReal_comp).const_mul (α m * β n * kloosterman m n c)
  refine h2.congr_deriv ?_
  unfold wSq
  push_cast; ring

end Goldbach1745928.V7.Spectral.HK1
