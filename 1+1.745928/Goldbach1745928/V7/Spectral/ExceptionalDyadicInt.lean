import Goldbach1745928.V7.Spectral.ExceptionalDyadic

/-!
# Exceptional spectrum: dyadic summation, integral (Eisenstein) version (owner: spec2)

No measurability of the integrands is needed (`lintegral_iUnion_le`).
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Goldbach1745928.V7.Spectral

lemma shell_coef_le {A x : ℝ} (hA : 0 ≤ A) (k : ℕ) (hk : (2 : ℝ) ^ k ≤ x) :
    A / (x ^ 2 * Real.sqrt x) ≤ A / (4 ^ k * Real.sqrt 2 ^ k) := by
  apply div_le_div_of_nonneg_left hA (by positivity)
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]
  have hs : Real.sqrt 2 ^ k = Real.sqrt (2 ^ k) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  rw [hs]
  have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
  exact mul_le_mul (pow_le_pow_left₀ h2k hk 2) (Real.sqrt_le_sqrt hk)
    (Real.sqrt_nonneg _) (by positivity)

lemma shell_term_le {A Lc V : ℝ} (hA : 0 ≤ A) (hLc : 0 ≤ Lc) (hV : 0 ≤ V) (k : ℕ) :
    A / (4 ^ k * Real.sqrt 2 ^ k) * (Lc * (((2 : ℝ) ^ (k + 1)) ^ 2 + V)) ≤
      A * (4 + V) * Lc * ((Real.sqrt 2)⁻¹) ^ k := by
  have hpos : (0 : ℝ) < 4 ^ k * Real.sqrt 2 ^ k := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have hρk : ((Real.sqrt 2)⁻¹) ^ k * Real.sqrt 2 ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have h4 : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * 4 ^ k := by
    rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring, pow_add, pow_mul]; norm_num; ring
  rw [h4]
  have h4k : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  calc A * (Lc * (4 * 4 ^ k + V)) ≤ A * (Lc * (4 * 4 ^ k + V * 4 ^ k)) := by
        gcongr; nlinarith
    _ = A * (4 + V) * (((Real.sqrt 2)⁻¹) ^ k * Real.sqrt 2 ^ k) * 4 ^ k * Lc := by
        rw [hρk]; ring
    _ = _ := by ring

/-- Shells: `s 0 = [-1,1]`, `s (i+1) = {2^i ≤ |r| ≤ 2^{i+1}}`. -/
def shell (i : ℕ) : Set ℝ :=
  if i = 0 then Set.Icc (-1) 1 else {r | (2 : ℝ) ^ (i - 1) ≤ |r| ∧ |r| ≤ 2 ^ i}

lemma shell_subset (i : ℕ) : shell i ⊆ Set.Icc (-(2 : ℝ) ^ i) (2 ^ i) := by
  intro r hr
  unfold shell at hr
  split_ifs at hr with h
  · subst h; simpa using hr
  · exact abs_le.mp hr.2

lemma measurableSet_shell (i : ℕ) : MeasurableSet (shell i) := by
  unfold shell; split_ifs
  · exact measurableSet_Icc
  · exact (measurableSet_le measurable_const measurable_abs).inter
      (measurableSet_le measurable_abs measurable_const)

lemma iUnion_shell : (⋃ i, shell i) = Set.univ := by
  ext r
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases h : |r| ≤ 1
  · exact ⟨0, by simp [shell, abs_le.mp h]⟩
  · push Not at h
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near h.le (by norm_num : (1 : ℝ) < 2)
    exact ⟨k + 1, by simp [shell, hk1, hk2.le]⟩

theorem dyadic_combine_lintegral {ι : Type*} [Fintype ι] (F : ι → ℝ → ℝ≥0∞) (g : ℝ → ℝ)
    {A0 A Lc V : ℝ} (hA0 : 0 ≤ A0) (hA : 0 ≤ A) (hLc : 0 ≤ Lc) (hV : 0 ≤ V)
    (hg1 : ∀ r, |r| ≤ 1 → g r ≤ A0)
    (hg2 : ∀ r, 1 ≤ |r| → g r ≤ A / (|r| ^ 2 * Real.sqrt |r|))
    (hLS : ∀ K : ℝ, 1 ≤ K →
      ∑ c, ∫⁻ r in Set.Icc (-K) K, F c r ≤ ENNReal.ofReal (Lc * (K ^ 2 + V))) :
    ∑ c, ∫⁻ r, F c r * ENNReal.ofReal (g r) ≤
      ENNReal.ofReal ((A0 + 16 * A) * Lc * (1 + V)) := by
  set cc : ℕ → ℝ := fun i => if i = 0 then A0 else A / (4 ^ (i - 1) * Real.sqrt 2 ^ (i - 1))
    with hcc
  have hcc0 : ∀ i, 0 ≤ cc i := fun i => by
    simp only [hcc]; split_ifs
    · exact hA0
    · positivity
  have hgs : ∀ i, ∀ r ∈ shell i, g r ≤ cc i := by
    intro i r hr
    simp only [hcc]
    unfold shell at hr
    split_ifs at hr ⊢ with h
    · exact hg1 r (abs_le.mpr hr)
    · have h1 : (1 : ℝ) ≤ |r| := le_trans (one_le_pow₀ (by norm_num)) hr.1
      exact (hg2 r h1).trans (shell_coef_le hA (i - 1) hr.1)
  have hper : ∀ c, ∫⁻ r, F c r * ENNReal.ofReal (g r) ≤
      ∑' i, ENNReal.ofReal (cc i) * ∫⁻ r in Set.Icc (-(2 : ℝ) ^ i) (2 ^ i), F c r := by
    intro c
    rw [← setLIntegral_univ, ← iUnion_shell]
    refine (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun i => ?_)
    calc ∫⁻ r in shell i, F c r * ENNReal.ofReal (g r)
        ≤ ∫⁻ r in shell i, F c r * ENNReal.ofReal (cc i) :=
          setLIntegral_mono' (measurableSet_shell i) fun r hr => by
            gcongr; exact hgs i r hr
      _ = ENNReal.ofReal (cc i) * ∫⁻ r in shell i, F c r := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
      _ ≤ _ := by gcongr; exact shell_subset i
  refine (Finset.sum_le_sum fun c _ => hper c).trans ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp_rw [← Finset.mul_sum]
  have hterm : ∀ i, ENNReal.ofReal (cc i) * ∑ c, ∫⁻ r in Set.Icc (-(2 : ℝ) ^ i) (2 ^ i), F c r
      ≤ ENNReal.ofReal (cc i * (Lc * (((2 : ℝ) ^ i) ^ 2 + V))) := by
    intro i
    rw [ENNReal.ofReal_mul (hcc0 i)]
    gcongr; exact hLS _ (one_le_pow₀ (by norm_num))
  refine (ENNReal.tsum_le_tsum hterm).trans (ENNReal.tsum_le_of_sum_range_le fun n => ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by
    have := hcc0 i; positivity]
  apply ENNReal.ofReal_le_ofReal
  have hAL : 0 ≤ A * Lc := mul_nonneg hA hLc
  rcases n with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  rw [Finset.sum_range_succ']
  have hs : ∑ i ∈ range m, cc (i + 1) * (Lc * (((2 : ℝ) ^ (i + 1)) ^ 2 + V)) ≤
      A * (4 + V) * Lc * 4 := by
    calc ∑ i ∈ range m, cc (i + 1) * (Lc * (((2 : ℝ) ^ (i + 1)) ^ 2 + V))
        ≤ ∑ i ∈ range m, A * (4 + V) * Lc * ((Real.sqrt 2)⁻¹) ^ i :=
          Finset.sum_le_sum fun i _ => by
            simp only [hcc, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero i)]
            exact shell_term_le hA hLc hV i
      _ = A * (4 + V) * Lc * ∑ i ∈ range m, ((Real.sqrt 2)⁻¹) ^ i := by rw [Finset.mul_sum]
      _ ≤ _ := by gcongr; exact geom_sqrt_two m
  simp only [hcc, if_pos rfl, pow_zero, one_pow]
  nlinarith

end Goldbach1745928.V7.Spectral
