import Goldbach1745928.V7.Spectral.LargeSieveL8H

/-!
# L9a: summability of the Kloosterman side and the split `γ ≤ T` / `γ > T`
-/

noncomputable section

open Finset ComplexConjugate MeasureTheory

namespace Goldbach1745928.V7.Spectral

/-- The small-moduli part of the Kloosterman side. -/
def kSideS (q : ℕ) (σ : SL2R) (T : ℝ) (m n : ℤ) (φ : ℝ → ℂ) : ℂ :=
  ∑' γ : modulusSet q σ σ, if T < (γ : ℝ) then 0 else (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
    kloostermanSum q σ σ m n γ * φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)

lemma summable_side {D : SpectralFamily} (hKz : KuznetsovHyp D) (K : ℝ) (hK : 1 ≤ K)
    {q : ℕ} {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ) (m n : ℤ) (hmn : (m : ℝ) * n ≠ 0) :
    Summable (fun γ : modulusSet q σ σ => (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
      kloostermanSum q σ σ m n γ *
        plusTransform (ksKernel K) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)) := by
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  obtain ⟨CH, hCH, hb⟩ := ksH_bound
  set x0 := 4 * Real.pi * Real.sqrt |(m : ℝ) * n| with hx0
  have hx0pos : 0 < x0 := by
    have : 0 < Real.sqrt |(m : ℝ) * n| := Real.sqrt_pos.mpr (abs_pos.mpr hmn)
    positivity
  have hsum := summable_modulus_inv_sq hq hll
  set A := x0 ^ 2 * CH * K ^ 2 with hA
  have hexp := exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)
  set I := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * u) with hI
  refine Summable.of_norm_bounded ((hsum.mul_left (4 / Real.pi ^ 2 * A * I))) fun γ => ?_
  have hγ0 : (0 : ℝ) < γ := γ.2.1
  have hbd : ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖fubTerm q σ K m n γ u‖ ≤ A * (1 / (γ : ℝ) ^ 2) * Real.exp (-(1 / 2) * u) :=
    fun u hu => norm_fubTerm_le hq hσ hll hdi hCH hb K hK m n γ (le_of_lt hu)
  have heq : (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
      plusTransform (ksKernel K) (x0 / γ) =
      ((4 / Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ), fubTerm q σ K m n γ u := by
    rw [plusTransform_ks hKz K hK (ksKernel_test K hK) (ksH_integrableOn K hK) _ (by positivity)]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1; funext u
    simp only [fubTerm, cosW]; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hint : ‖∫ u in Set.Ioi (0 : ℝ), fubTerm q σ K m n γ u‖ ≤ A * (1 / (γ : ℝ) ^ 2) * I := by
    rw [hI, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hexp.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi hbd)
  calc 4 / Real.pi ^ 2 * ‖∫ u in Set.Ioi (0 : ℝ), fubTerm q σ K m n γ u‖
      ≤ 4 / Real.pi ^ 2 * (A * (1 / (γ : ℝ) ^ 2) * I) := by gcongr
    _ = _ := by ring

lemma side_split {D : SpectralFamily} (hKz : KuznetsovHyp D) (K : ℝ) (hK : 1 ≤ K)
    {q : ℕ} {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ) (T : ℝ) (m n : ℤ)
    (hmn : (m : ℝ) * n ≠ 0) :
    kloostermanSide q σ σ m n (plusTransform (ksKernel K)) =
      kSideS q σ T m n (plusTransform (ksKernel K)) +
        kSideL q σ T m n (plusTransform (ksKernel K)) := by
  have hs := summable_side hKz K hK hc m n hmn
  have h1 : Summable (fun γ : modulusSet q σ σ => if T < (γ : ℝ) then 0 else
      (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        plusTransform (ksKernel K) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)) := by
    refine Summable.of_norm_bounded hs.norm fun γ => ?_
    split_ifs <;> (simp; try positivity)
  have h2 : Summable (fun γ : modulusSet q σ σ => if T < (γ : ℝ) then
      (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        plusTransform (ksKernel K) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) else 0) := by
    refine Summable.of_norm_bounded hs.norm fun γ => ?_
    split_ifs <;> (simp; try positivity)
  unfold kloostermanSide kSideS kSideL
  rw [← h1.tsum_add h2]
  refine tsum_congr fun γ => ?_
  split_ifs <;> simp

end Goldbach1745928.V7.Spectral
