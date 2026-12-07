import Goldbach1745928.V7.Sieve.RosserStatement
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourceIntegralDDE
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourcePairingFinal
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePTail
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiContinuousLowerFactorSecondInterval
import MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965Section13HatSource

/-!
# Suzuki's continuous factors are the Jurkat–Richert functions, for all `s`

`1 + T⁺ = F` on `(1,∞)` and `1 - T⁻ = f` on `[2,∞)`, by induction on unit
intervals from the integral delay equations of the Suzuki source series.
-/

noncomputable section

open MeasureTheory intervalIntegral Set

namespace Goldbach1745928.V7.Sieve

open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

private abbrev Hj := jr1965Section13HatLayers
private theorem hHj : Section13HatSourceContract Hj := jr1965Section13HatSourceContract

private theorem tPlus_init {s : ℝ} (h1 : 1 < s) (h3 : s ≤ 3) :
    1 + suzukiProposition118SourceTPlus s = jr1965F s := by
  have h := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hHj h1 h3
  rw [suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract hHj] at h
  rw [jr1965F_eq_of_le_three h3]
  have hs : s ≠ 0 := by linarith
  field_simp
  linarith

private theorem shift_integrable {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) {x y : ℝ}
    (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => φ (t - 1)) volume x y := by
  apply ContinuousOn.intervalIntegrable
  apply hφ.comp (continuousOn_id.sub continuousOn_const)
  intro t ht
  rw [uIcc_of_le hxy] at ht
  simp only [mem_Ioi, Pi.sub_apply, id]; linarith [ht.1]

private theorem lower_step {n : ℕ}
    (hB : ∀ s : ℝ, 1 < s → s ≤ n + 3 → 1 + suzukiProposition118SourceTPlus s = jr1965F s)
    {s : ℝ} (h2 : 2 ≤ s) (hs : s ≤ n + 1 + 2) :
    1 - suzukiProposition118SourceTMinus s = jr1965f s := by
  have hT := suzukiProposition118SourceTMinus_weighted_sub hHj (le_refl 2) h2
  rw [suzukiProposition118SourceTMinus_at_two_eq_one hHj] at hT
  have hcongr : (∫ t in (2 : ℝ)..s, suzukiProposition118SourceTPlus (t - 1)) =
      ∫ t in (2 : ℝ)..s, (jr1965F (t - 1) - 1) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le h2] at ht
    have := hB (t - 1) (by linarith [ht.1]) (by linarith [ht.2])
    linarith
  rw [hcongr, intervalIntegral.integral_sub (shift_integrable continuousOn_jr1965F le_rfl h2)
    intervalIntegrable_const, intervalIntegral.integral_const] at hT
  have hf := jr1965f_integral_recurrence (le_refl 2) h2
  rw [jr1965f_initial le_rfl] at hf
  simp only [smul_eq_mul, mul_one, mul_zero, zero_add] at hT hf
  have hs0 : s ≠ 0 := by linarith
  apply mul_left_cancel₀ hs0
  linarith

private theorem upper_step {n : ℕ}
    (hA : ∀ s : ℝ, 2 ≤ s → s ≤ n + 1 + 2 → 1 - suzukiProposition118SourceTMinus s = jr1965f s)
    {s : ℝ} (h1 : 1 < s) (hs : s ≤ n + 1 + 3) :
    1 + suzukiProposition118SourceTPlus s = jr1965F s := by
  rcases le_or_gt s 3 with h3 | h3
  · exact tPlus_init h1 h3
  have hT := suzukiProposition118SourceTPlus_weighted_sub hHj (le_refl 3) h3.le
  have hcongr : (∫ t in (3 : ℝ)..s, suzukiProposition118SourceTMinus (t - 1)) =
      ∫ t in (3 : ℝ)..s, (1 - jr1965f (t - 1)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h3.le] at ht
    have := hA (t - 1) (by linarith [ht.1]) (by linarith [ht.2])
    simp only
    linarith
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
    (shift_integrable continuousOn_jr1965f (by norm_num) h3.le),
    intervalIntegral.integral_const] at hT
  have hF := jr1965F_integral_recurrence (by norm_num : (2 : ℝ) ≤ 3) h3.le
  have h3F := tPlus_init (by norm_num : (1 : ℝ) < 3) le_rfl
  simp only [smul_eq_mul, mul_one] at hT
  have hs0 : s ≠ 0 := by linarith
  apply mul_left_cancel₀ hs0
  nlinarith

private theorem factors_eq (n : ℕ) :
    (∀ s : ℝ, 2 ≤ s → s ≤ n + 2 → 1 - suzukiProposition118SourceTMinus s = jr1965f s) ∧
    (∀ s : ℝ, 1 < s → s ≤ n + 3 → 1 + suzukiProposition118SourceTPlus s = jr1965F s) := by
  induction n with
  | zero =>
    refine ⟨fun s h2 hs => ?_, fun s h1 hs => tPlus_init h1 (by simpa using hs)⟩
    have : s = 2 := by push_cast at hs; linarith
    subst this
    rw [suzukiProposition118SourceTMinus_at_two_eq_one hHj, jr1965f_initial le_rfl]; ring
  | succ n ih =>
    have hA : ∀ s : ℝ, 2 ≤ s → s ≤ n + 1 + 2 →
        1 - suzukiProposition118SourceTMinus s = jr1965f s :=
      fun s h2 hs => lower_step ih.2 h2 hs
    refine ⟨fun s h2 hs => hA s h2 (by push_cast at hs; linarith),
      fun s h1 hs => upper_step hA h1 (by push_cast at hs; linarith)⟩

/-- Suzuki's continuous upper factor is the Jurkat–Richert `F` on `(1,∞)`. -/
theorem suzukiContinuousUpperFactor_eq_jr1965F {s : ℝ} (hs : 1 < s) :
    suzukiContinuousUpperFactor s = jr1965F s :=
  (factors_eq ⌈s⌉₊).2 s hs (by linarith [Nat.le_ceil s])

/-- Suzuki's continuous lower factor is the Jurkat–Richert `f` on `[2,∞)`. -/
theorem suzukiContinuousLowerFactor_eq_jr1965f {s : ℝ} (hs : 2 ≤ s) :
    suzukiContinuousLowerFactor s = jr1965f s :=
  (factors_eq ⌈s⌉₊).1 s hs (by linarith [Nat.le_ceil s])

end Goldbach1745928.V7.Sieve
