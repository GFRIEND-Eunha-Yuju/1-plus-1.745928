import Goldbach1745928.V7.Weight.BuchstabRootG2C0
import Goldbach1745928.V7.Weight.BuchstabRootG2C1
import Goldbach1745928.V7.Weight.BuchstabRootG2C2
import Goldbach1745928.V7.Weight.BuchstabRootG2C3
import Goldbach1745928.V7.Weight.BuchstabRootG2C4
import Goldbach1745928.V7.Weight.BuchstabRootG2C5
import Goldbach1745928.V7.Weight.BuchstabRootG2C6
import Goldbach1745928.V7.Weight.BuchstabRootG2C7
import Goldbach1745928.V7.Weight.BuchstabRootG2C8
import Goldbach1745928.V7.Weight.BuchstabRootG2C9
import Goldbach1745928.V7.Weight.BuchstabRootG2C10
import Goldbach1745928.V7.Weight.BuchstabRootG2C11
import Goldbach1745928.V7.Weight.BuchstabRootG2C12
import Goldbach1745928.V7.Weight.BuchstabRootG2C13
import Goldbach1745928.V7.Weight.BuchstabRootG2C14
import Goldbach1745928.V7.Weight.BuchstabRootG2C15
import Goldbach1745928.V7.Weight.BuchstabRootG2C16

/-!
# Second-level gain of the root tree for `S₂` (eunha2)

`rootG2 (31/200) ≥ 0.0116`: the inner `y`-integral is bounded below on 1700 strips
`x ∈ [7/100 + i/20000, 7/100 + (i+1)/20000]` by exact integration in `y` against
`Γ = ∫ 𝒻` (`BuchstabRootG2Int`, `BuchstabRootG2Tab`); the strip sums are kernel-checked in
`BuchstabRootG2C*` (generator `scripts_eunha2/rootg2_gen.py`, value `≈ 0.0117758`).
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

def g2Cst : ℕ → ℚ
  | 0 => (20431969 / 250000000000000 : ℚ)
  | 1 => (512497097 / 250000000000000 : ℚ)
  | 2 => (604548811 / 50000000000000 : ℚ)
  | 3 => (43925916961 / 1000000000000000 : ℚ)
  | 4 => (15455618049 / 125000000000000 : ℚ)
  | 5 => (292818946543 / 1000000000000000 : ℚ)
  | 6 => (523271344753 / 1000000000000000 : ℚ)
  | 7 => (170623795457 / 250000000000000 : ℚ)
  | 8 => (613026153463 / 1000000000000000 : ℚ)
  | 9 => (88502868603 / 250000000000000 : ℚ)
  | 10 => (178962989119 / 1000000000000000 : ℚ)
  | 11 => (78350692031 / 1000000000000000 : ℚ)
  | 12 => (7248897549 / 250000000000000 : ℚ)
  | 13 => (4246554349 / 500000000000000 : ℚ)
  | 14 => (40630119 / 25000000000000 : ℚ)
  | 15 => (19609143 / 200000000000000 : ℚ)
  | 16 => (0 / 1 : ℚ)
  | _ => 0

theorem g2_chunks : ∀ k < 17, ((g2Cst k : ℚ) : ℝ) ≤
    ∫ x in (g2x (100 * k) : ℝ)..(g2x (100 * (k + 1))), g2F x := by
  intro k hk
  interval_cases k
  · have h := g2Sum_le g2L0 0 (by decide)
    rw [show 0 + g2L0.length = 100 * (0 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T0
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L1 100 (by decide)
    rw [show 100 + g2L1.length = 100 * (1 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T1
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L2 200 (by decide)
    rw [show 200 + g2L2.length = 100 * (2 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T2
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L3 300 (by decide)
    rw [show 300 + g2L3.length = 100 * (3 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T3
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L4 400 (by decide)
    rw [show 400 + g2L4.length = 100 * (4 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T4
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L5 500 (by decide)
    rw [show 500 + g2L5.length = 100 * (5 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T5
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L6 600 (by decide)
    rw [show 600 + g2L6.length = 100 * (6 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T6
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L7 700 (by decide)
    rw [show 700 + g2L7.length = 100 * (7 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T7
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L8 800 (by decide)
    rw [show 800 + g2L8.length = 100 * (8 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T8
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L9 900 (by decide)
    rw [show 900 + g2L9.length = 100 * (9 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T9
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L10 1000 (by decide)
    rw [show 1000 + g2L10.length = 100 * (10 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T10
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L11 1100 (by decide)
    rw [show 1100 + g2L11.length = 100 * (11 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T11
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L12 1200 (by decide)
    rw [show 1200 + g2L12.length = 100 * (12 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T12
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L13 1300 (by decide)
    rw [show 1300 + g2L13.length = 100 * (13 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T13
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L14 1400 (by decide)
    rw [show 1400 + g2L14.length = 100 * (14 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T14
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L15 1500 (by decide)
    rw [show 1500 + g2L15.length = 100 * (15 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T15
    simpa [g2Cst] using h'.trans h
  · have h := g2Sum_le g2L16 1600 (by decide)
    rw [show 1600 + g2L16.length = 100 * (16 + 1) by decide] at h
    have h' := (Rat.cast_le (K := ℝ)).2 g2T16
    simpa [g2Cst] using h'.trans h

theorem g2_total : (116 / 10000 : ℝ) / 4 ≤ ∫ x in (7 / 100 : ℝ)..(31 / 200), g2F x := by
  have hs := intervalIntegral.sum_integral_adjacent_intervals (f := g2F) (μ := volume)
    (a := fun k : ℕ => ((g2x (100 * k) : ℚ) : ℝ)) (n := 17) (fun k hk => by
      apply g2F_int
      · have := g2x_ge (100 * k); unfold hRoot; linarith
      · have : ((100 * k : ℕ) : ℝ) ≤ ((100 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
        unfold g2x g2X0 g2DX; push_cast at this ⊢; linarith
      · have : ((100 * (k + 1) : ℕ) : ℝ) ≤ 1700 := by exact_mod_cast (by omega)
        unfold g2x g2X0 g2DX; push_cast at this ⊢; linarith)
  have e0 : ((g2x (100 * 0) : ℚ) : ℝ) = 7 / 100 := by norm_num [g2x, g2X0, g2DX]
  have e1 : ((g2x (100 * 17) : ℚ) : ℝ) = 31 / 200 := by norm_num [g2x, g2X0, g2DX]
  rw [e0, e1] at hs
  rw [← hs]
  have hle : ∑ k ∈ Finset.range 17, ((g2Cst k : ℚ) : ℝ) ≤
      ∑ k ∈ Finset.range 17, ∫ x in (g2x (100 * k) : ℝ)..(g2x (100 * (k + 1))), g2F x :=
    Finset.sum_le_sum fun k hk => g2_chunks k (Finset.mem_range.1 hk)
  refine le_trans ?_ hle
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, g2Cst]
  norm_num

theorem rootG2_s2 : (116 / 10000 : ℝ) ≤ rootG2 (31 / 200) := by
  have hz : hRoot ≤ (31 / 200 : ℝ) := by norm_num [hRoot]
  have hint : IntegrableOn g2F (Ico hRoot (31 / 200)) := by
    have := g2F_int le_rfl hz (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hz] at this
    exact this.mono_set Ico_subset_Icc_self
  have hmono : ∫ x in Ico (7 / 100 : ℝ) (31 / 200), g2F x ≤ ∫ x in Ico hRoot (31 / 200), g2F x :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx => g2F_nonneg hx.1)
      (Ico_subset_Ico (by norm_num [hRoot]) le_rfl : Ico (7 / 100 : ℝ) (31 / 200) ⊆ _).eventuallyLE
  rw [g2_setInt_Ico _ (by norm_num)] at hmono
  have ht := g2_total
  show (116 / 10000 : ℝ) ≤ 4 * ∫ x in Ico hRoot (31 / 200), g2F x
  linarith

end Goldbach1745928.V7.Weight
